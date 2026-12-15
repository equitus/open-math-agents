import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H4.R1.H2`

Proves `closes [(3, 3, true), (7, 1, true), (13, 2, true), (19, 1, true), (29, 1, true)] 999 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `2457 = 3^3 * 7 * 13`:** `BAD2457 = [2, 5, 6, 15, 18]` (`H = 18`, `step = 2`,
   `U = 2004`, `81 * 2457 ≤ 100 * 2004`), lifted by `13` (`checkModCover`), then new primes `19`, `29`,
   and `p6, p7, p8` purely algebraically from `999 ≤ p6 < p7 < p8` and `n < 10^21`.
2. **Algebraic elimination of `2, 5, 6, 15`:** `9 ∣ s5` and `9 ∣ n` force `9 ∣ E`, leaving only
   `E = 18` and `27 ∤ sigma 1 n`, which forces `3 ∤ powSum p6 e6`, `3 ∤ powSum p7 e7`, `3 ∤ powSum p8 e8`.
3. **Kernel verification of `E ≠ 18`:** `999 ≤ p6 ≤ 1674` splits into 4 `210`-residue blocks
   (`840, 1050, 1260, 1470`) with `16,333` total `w7` leaves checked via `decide +kernel`.
-/

namespace OMA.OddWeirdBox_13_39039_23c

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- ## Section 1: Pure `ℕ` divisor-sum, abundance, and divisibility helpers -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => powSum p k * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_ge_pow_add_prev (p : ℕ) : ∀ c : ℕ, p ^ (c + 1) + p ^ c ≤ powSum p (c + 1)
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_ge_pow_add_prev p k
    rw [powSum]
    calc p ^ (k + 2) + p ^ (k + 1)
        = (p ^ (k + 1) + p ^ k) * p := by rw [pow_succ, pow_succ]; ring
      _ ≤ powSum p (k + 1) * p := Nat.mul_le_mul_right p ih
      _ ≤ powSum p (k + 1) * p + 1 := Nat.le_add_right _ _

lemma powSum_prev_ratio {p e : ℕ} (he : 2 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p (e - 1) * p := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  have hsub : c + 2 - 1 = c + 1 := by omega
  rw [hsub]
  have h3 := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ (c + 1)
      = (p ^ (c + 1) + p ^ c) * p := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) * p := Nat.mul_le_mul_right p h3

lemma powSum_one_le_ratio {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p e := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  have hsub : c + 1 - 1 = c := by omega
  rw [hsub]
  have h := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ c = p ^ (c + 1) + p ^ c := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) := h

lemma powSum_ge_ratio_step {w sw p e : ℕ} (hge : 2 * (w * p ^ e) ≤ sw * powSum p e) :
    ∀ k, 2 * (w * p ^ (e + k)) ≤ sw * powSum p (e + k)
  | 0 => by simpa using hge
  | k + 1 => by
    have ih := powSum_ge_ratio_step hge k
    have hex : e + (k + 1) = (e + k) + 1 := by omega
    rw [hex, pow_succ, powSum]
    calc 2 * (w * (p ^ (e + k) * p))
        = 2 * (w * p ^ (e + k)) * p := by ring
      _ ≤ sw * powSum p (e + k) * p := Nat.mul_le_mul_right p ih
      _ ≤ sw * (powSum p (e + k) * p + 1) := by
          have : sw * (powSum p (e + k) * p + 1) = sw * powSum p (e + k) * p + sw := by ring
          omega

lemma powSum_mul_sub_one {p : ℕ} (hp : 1 < p) : ∀ e, powSum p e * (p - 1) + 1 = p ^ (e + 1)
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    rw [powSum, add_mul, one_mul, pow_succ]
    have ih := powSum_mul_sub_one hp e
    have hmul : (powSum p e * p) * (p - 1) + p = p ^ (e + 1) * p := by
      calc (powSum p e * p) * (p - 1) + p
          = (powSum p e * (p - 1) + 1) * p := by ring
        _ = p ^ (e + 1) * p := by rw [ih]
    omega

lemma powSum_ratio_le {p a e : ℕ} (hp : 1 < p) (ha : 1 < a) (hle : a ≤ p) :
    powSum p e * (a - 1) < p ^ e * a := by
  have h1 := powSum_mul_sub_one hp e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have hmul : (powSum p e * (a - 1)) * (p - 1) < (p ^ e * a) * (p - 1) := by
    have hs1 : (powSum p e * (a - 1)) * (p - 1) = (powSum p e * (p - 1)) * (a - 1) := by ring
    rw [hs1]
    have hlt2 : (powSum p e * (p - 1)) * (a - 1) < p ^ (e + 1) * (a - 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have hle2 : p ^ (e + 1) * (a - 1) ≤ (p ^ e * a) * (p - 1) := by
      rw [pow_succ]
      have hineq : p * (a - 1) ≤ a * (p - 1) := by
        zify [show 1 ≤ a by omega, show 1 ≤ p by omega]; nlinarith
      calc p ^ e * p * (a - 1) = p ^ e * (p * (a - 1)) := by ring
        _ ≤ p ^ e * (a * (p - 1)) := Nat.mul_le_mul_left _ hineq
        _ = p ^ e * a * (p - 1) := by ring
    exact lt_of_lt_of_le hlt2 hle2
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma powSum_5_odd_mod3 : ∀ k, powSum 5 (2 * k + 1) % 3 = 0
  | 0 => by decide
  | k + 1 => by
    have ih := powSum_5_odd_mod3 k
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, powSum, powSum]
    omega

lemma powSum_5_step2 (e : ℕ) : powSum 5 (e + 2) = powSum 5 e * 25 + 6 := by
  rw [powSum, powSum]; ring

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma deficient_sigma_lt {d : ℕ} (hd : d.Deficient) : sigma 1 d < 2 * d := by
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow a b

lemma coprime_pow_prime_of_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) q :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow_left a

lemma ab_tail1 {m sm p1 e1 a1 : ℕ}
    (hp1 : 1 < p1) (ha1 : 1 < a1) (h1 : a1 ≤ p1)
    (hab : 2 * (m * p1 ^ e1) < sm * powSum p1 e1) :
    2 * m * (a1 - 1) < sm * a1 := by
  have hsm_pos : 0 < sm := by
    by_contra h0; have : sm = 0 := by omega
    rw [this, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1)) * p1 ^ e1 < (sm * a1) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a1 - 1) = (2 * m * (a1 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * (a1 - 1) = sm * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : sm * (p1 ^ e1 * a1) = (sm * a1) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail2 {m sm p1 e1 p2 e2 a1 a2 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (ha1 : 1 < a1) (ha2 : 1 < a2)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2) < sm * powSum p1 e1 * powSum p2 e2) :
    2 * m * (a1 - 1) * (a2 - 1) < sm * a1 * a2 := by
  have hstep1 := ab_tail1 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 ha2 h2 hab
  have hsm_pos : 0 < sm * a2 := by
    by_contra h0
    have h0' : sm * a2 = 0 := by omega
    have hsm0 : sm = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 < (sm * a1 * a2) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a1 - 1) = (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * (a1 - 1) = (sm * a2) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2) * (p1 ^ e1 * a1) = (sm * a1 * a2) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail3 {m sm p1 e1 p2 e2 p3 e3 a1 a2 a3 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) < sm * a1 * a2 * a3 := by
  have hstep1 := ab_tail2 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 ha2 ha3 h2 h3 hab
  have hsm_pos : 0 < sm * a2 * a3 := by
    by_contra h0
    have h0' : sm * a2 * a3 = 0 := by omega
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * (a1 - 1) =
        (sm * a2 * a3) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail4 {m sm p1 e1 p2 e2 p3 e3 p4 e4 a1 a2 a3 a4 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3) (hp4 : 1 < p4)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3) (ha4 : 1 < a4)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3) (h4 : a4 ≤ p4)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) < sm * a1 * a2 * a3 * a4 := by
  have hstep1 := ab_tail3 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 hp4 ha2 ha3 ha4 h2 h3 h4 hab
  have hsm_pos : 0 < sm * a2 * a3 * a4 := by
    by_contra h0
    have h0' : sm * a2 * a3 * a4 = 0 := by omega
    have h123 : sm * a2 * a3 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h123).resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a4 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * a4 * (a1 - 1) =
        (sm * a2 * a3 * a4) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3 * a4) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma unique_q_bounds {w sw q eq : ℕ} (hq : q.Prime) (heq : 2 ≤ eq)
    (hdef_w : sw < 2 * w)
    (hab : 2 * (w * q ^ eq) < sw * powSum q eq)
    (hdef_prev : sw * powSum q (eq - 1) < 2 * (w * q ^ (eq - 1))) :
    (2 * w - sw) * q < 2 * w ∧ 2 * w < (2 * w - sw) * (q + 1) := by
  set D := 2 * w - sw
  have hsum : sw + D = 2 * w := by omega
  have h1 : D * q < 2 * w := by
    have hcore : 2 * w * (q - 1) < sw * q := ab_tail1 hq.one_lt hq.one_lt le_rfl hab
    set q1 := q - 1
    have hq_eq : q = q1 + 1 := by have := hq.pos; omega
    rw [hq_eq] at hcore ⊢
    have hm1 : (sw + D) * (q1 + 1) = 2 * w * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
    have hex1 : (sw + D) * (q1 + 1) = sw * (q1 + 1) + D * (q1 + 1) := by ring
    have hex2 : 2 * w * (q1 + 1) = 2 * w * q1 + 2 * w := by ring
    omega
  have h2 : 2 * w < D * (q + 1) := by
    have hrat := powSum_prev_ratio (p := q) heq
    have hmul1 : (sw * (q + 1)) * q ^ (eq - 1) < (2 * w * q) * q ^ (eq - 1) := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hdef_prev hq.pos
      have ha2 : sw * ((q + 1) * q ^ (eq - 1)) ≤ sw * (powSum q (eq - 1) * q) :=
        Nat.mul_le_mul_left _ hrat
      have he1 : (sw * (q + 1)) * q ^ (eq - 1) = sw * ((q + 1) * q ^ (eq - 1)) := by ring
      have he2 : sw * (powSum q (eq - 1) * q) = sw * powSum q (eq - 1) * q := by ring
      have he3 : 2 * (w * q ^ (eq - 1)) * q = (2 * w * q) * q ^ (eq - 1) := by ring
      linarith only [ha1, ha2, he1, he2, he3]
    have hcore : sw * (q + 1) < 2 * w * q := Nat.lt_of_mul_lt_mul_right hmul1
    have hm1 : (sw + D) * (q + 1) = 2 * w * (q + 1) := congrArg (· * (q + 1)) hsum
    have hex1 : (sw + D) * (q + 1) = sw * (q + 1) + D * (q + 1) := by ring
    have hex2 : 2 * w * (q + 1) = 2 * w * q + 2 * w := by ring
    omega
  exact ⟨h1, h2⟩

lemma d_bound_tail3 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) * (p + 3) < sw * p * (p + 2) * (p + 4)) :
    (2 * w - sw) * (p - 1) < 3 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) * (p1 + 1 + 3) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + d * (p1 * (p1 + 2) * (p1 + 4)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) * (p1 + 1 + 4) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by ring
  have hlt1 : d * (p1 * (p1 + 2) * (p1 + 4)) < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by omega
  have hpoly : p1 * (p1 ^ 2 + 5 * p1 + 5) ≤ p1 * (p1 + 2) * (p1 + 4) := by nlinarith
  have hlt2 : (d * p1) * (p1 ^ 2 + 5 * p1 + 5) < (3 * sw) * (p1 ^ 2 + 5 * p1 + 5) := by
    calc (d * p1) * (p1 ^ 2 + 5 * p1 + 5)
        = d * (p1 * (p1 ^ 2 + 5 * p1 + 5)) := by ring
      _ ≤ d * (p1 * (p1 + 2) * (p1 + 4)) := Nat.mul_le_mul_left d hpoly
      _ < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := hlt1
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail2 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) < sw * p * (p + 2)) :
    (2 * w - sw) * (p - 1) < 2 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) = sw * (p1 * (p1 + 2)) + d * (p1 * (p1 + 2)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) = sw * (p1 * (p1 + 2)) + sw * (2 * p1 + 3) := by ring
  have hlt1 : d * (p1 * (p1 + 2)) < sw * (2 * p1 + 3) := by omega
  have hpoly : p1 * (2 * p1 + 3) ≤ 2 * (p1 * (p1 + 2)) := by nlinarith
  have hlt2 : (d * p1) * (2 * p1 + 3) < (2 * sw) * (2 * p1 + 3) := by
    calc (d * p1) * (2 * p1 + 3)
        = d * (p1 * (2 * p1 + 3)) := by ring
      _ ≤ d * (2 * (p1 * (p1 + 2))) := Nat.mul_le_mul_left d hpoly
      _ = 2 * (d * (p1 * (p1 + 2))) := by ring
      _ < 2 * (sw * (2 * p1 + 3)) := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      _ = (2 * sw) * (2 * p1 + 3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail1 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 2 ≤ p)
    (hab : 2 * w * (p - 1) < sw * p) :
    (2 * w - sw) * (p - 1) < sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  nlinarith

lemma deficient_lower_p {w sw p e : ℕ} (_hp : 0 < p) (he : 1 ≤ e) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e)) :
    sw < (2 * w - sw) * p := by
  have hr := powSum_one_le_ratio (p := p) he
  have hmul : (sw * (p + 1)) * p ^ (e - 1) < (2 * w * p) * p ^ (e - 1) := by
    have hpow : p * p ^ (e - 1) = p ^ e := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he]
    calc (sw * (p + 1)) * p ^ (e - 1)
        = sw * ((p + 1) * p ^ (e - 1)) := by ring
      _ ≤ sw * powSum p e := Nat.mul_le_mul_left sw hr
      _ < 2 * (w * p ^ e) := hdef
      _ = 2 * (w * (p * p ^ (e - 1))) := by rw [hpow]
      _ = (2 * w * p) * p ^ (e - 1) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  have hw : 2 * w = sw + (2 * w - sw) := by omega
  nlinarith

lemma mod4_of_exact_three {m : ℕ} (hodd : Odd m) (hcop : Nat.Coprime 3 m) :
    4 ∣ sigma 1 (3 * m) ∧ (2 * (3 * m)) % 4 = 2 := by
  have hsig3 : sigma 1 3 = 4 := by
    have : (3 : ℕ) = 3 ^ 1 := by decide
    rw [this, ← powSum_eq_sigma Nat.prime_three]; decide
  rw [sigma_mul_coprime hcop, hsig3]
  refine ⟨dvd_mul_right 4 _, ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma excess_lt_div9 {w p e : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (_he : 1 ≤ e)
    (hdef_w : sigma 1 w < 2 * w) (hcop : Nat.Coprime w (p ^ e)) :
    9 * (sigma 1 (w * p ^ e) - 2 * (w * p ^ e)) < w * p ^ e := by
  have hsig : sigma 1 (w * p ^ e) = sigma 1 w * powSum p e := by
    rw [sigma_mul_coprime hcop, powSum_eq_sigma hp]
  have hps := powSum_mul_sub_one hp.one_lt e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have h1 : sigma 1 (w * p ^ e) * (p - 1) < 2 * (w * p ^ e) * p := by
    rw [hsig, mul_assoc]
    calc sigma 1 w * (powSum p e * (p - 1))
        ≤ 2 * w * (powSum p e * (p - 1)) := Nat.mul_le_mul_right _ (le_of_lt hdef_w)
      _ < 2 * w * p ^ (e + 1) := by
          have hw_pos : 0 < 2 * w := by omega
          exact Nat.mul_lt_mul_of_pos_left hlt hw_pos
      _ = 2 * (w * p ^ e) * p := by rw [pow_succ]; ring
  set n := w * p ^ e
  set sn := sigma 1 n
  have h2 : (sn - 2 * n) * (p - 1) < 2 * n := by
    by_cases hle : 2 * n ≤ sn
    · have : sn * (p - 1) = (sn - 2 * n) * (p - 1) + 2 * n * (p - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      have : 2 * n * p = 2 * n * (p - 1) + 2 * n := by
        have hp1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp1]
        ring
      omega
    · have : sn - 2 * n = 0 := by omega
      rw [this, zero_mul]
      have hw_pos : 0 < w := by omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos hw_pos (pow_pos hp.pos e))
  have h18 : 18 * (sn - 2 * n) ≤ (sn - 2 * n) * (p - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} (ha : n.Abundant) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hsum : T.sum id = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  simp only [id_eq] at hsum
  rw [sigma_one_apply] at hsum
  omega


lemma mod4_sub_of_dvd4_odd {s w : ℕ} (h4 : 4 ∣ s) (hodd : Odd w) :
    (2 * w < s → (s - 2 * w) % 4 = 2) ∧ (s < 2 * w → (2 * w - s) % 4 = 2) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ := hodd; constructor <;> intro h <;> omega

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

/- ## Section 2: Unified `CovBad` bitmask+greedy certificates and lifting lemmas -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.ble_eq] at h1; omega

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.blt_eq] at h1; omega

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.beq_eq] at h1; exact h h1

def SBad (bad : List ℕ) (U x : ℕ) : Prop := x ≤ U ∧ x ∉ bad

def CovBad (bad : List ℕ) (m U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ m.properDivisors, T.sum id = x

def CovBadSet (bad : List ℕ) (S : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ S, T.sum id = x

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

lemma subsetMask_sound : ∀ (l : List ℕ) (x : ℕ), l.Nodup → (subsetMask l).testBit x = true →
    ∃ T ⊆ l.toFinset, T.sum id = x
  | [], x, _, h => by
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        rw [Nat.testBit_succ] at h
        simp at h
    subst hx0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, x, hnd, h => by
    have hnd_pair := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨hge, h2⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds x hnd_pair.2 h1
      exact ⟨T, hT.trans (by intro y hy; simp [hy]), hTsum⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds (x - d) hnd_pair.2 h2
      have hd_not : d ∉ T := fun hd => hnd_pair.1 (List.mem_toFinset.mp (hT hd))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hd_not, hTsum]; simp only [id_eq]; omega

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

lemma isStrictInc_lt_all : ∀ (a : ℕ) (l : List ℕ), isStrictInc (a :: l) = true → ∀ y ∈ l, a < y
  | _, [], _, _, hy => by simp at hy
  | a, b :: rest, h, y, hy => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact lt_trans h.1 (isStrictInc_lt_all b rest h.2 y hy')

lemma isStrictInc_nodup : ∀ (l : List ℕ), isStrictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro ha
      exact lt_irrefl a (isStrictInc_lt_all a rest h a ha)
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b bs =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact isStrictInc_nodup (b :: bs) h.2

def checkGreedyBad (H : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: ds => Nat.ble (d + H) cur && checkGreedyBad H (cur + d) ds

lemma covBadSet_insert {bad : List ℕ} {H : ℕ} {S : Finset ℕ} {cur d : ℕ}
    (hH : ∀ b ∈ bad, b ≤ H) (hcov : CovBadSet bad S cur)
    (hnd : d ∉ S) (hstep : d + H ≤ cur) :
    CovBadSet bad (insert d S) (cur + d) := by
  intro x hx
  by_cases hle : x ≤ cur
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (Finset.subset_insert d S), hTs⟩
  · have hxd : SBad bad cur (x - d) := by
      refine ⟨by have := hx.1; omega, ?_⟩
      intro hmem
      have := hH (x - d) hmem
      omega
    obtain ⟨T, hT, hTs⟩ := hcov (x - d) hxd
    have hdT : d ∉ T := fun h => hnd (hT h)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hTs]; simp only [id_eq]; omega

lemma checkGreedyBad_sound {bad : List ℕ} {H : ℕ} (hH : ∀ b ∈ bad, b ≤ H) :
    ∀ (tail : List ℕ) (S : Finset ℕ) (cur : ℕ),
    CovBadSet bad S cur → tail.Nodup → (∀ d ∈ tail, d ∉ S) →
    checkGreedyBad H cur tail = true →
    CovBadSet bad (S ∪ tail.toFinset) (cur + tail.sum)
  | [], S, cur, hcov, _, _, _ => by simpa using hcov
  | d :: ds, S, cur, hcov, hnd, hdisj, hchk => by
    simp only [checkGreedyBad, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨hstep, hrest⟩ := hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hcov1 := covBadSet_insert hH hcov (hdisj d (List.mem_cons_self ..)) hstep
    have hdisj1 : ∀ y ∈ ds, y ∉ insert d S := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyS
      · exact hnd_p.1 hy
      · exact hdisj y (List.mem_cons_of_mem d hy) hyS
    have h2 := checkGreedyBad_sound hH ds (insert d S) (cur + d) hcov1 hnd_p.2 hdisj1 hrest
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by ext y; simp
    have hsum : cur + d + ds.sum = cur + (d :: ds).sum := by simp [List.sum_cons]; omega
    rw [hunion, hsum] at h2
    exact h2

def checkCovBad (bad : List ℕ) (H m hi : ℕ) (pref tail : List ℕ) : Bool :=
  let all := pref ++ tail
  bad.all (fun b => Nat.ble b H) &&
  isStrictInc all &&
  all.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
  let mask := subsetMask pref
  (List.range (hi + 1)).all (fun x => bad.elem x || mask.testBit x) &&
  checkGreedyBad H hi tail

lemma covBad_of_check {bad : List ℕ} {H m hi : ℕ} {pref tail : List ℕ}
    (h : checkCovBad bad H m hi pref tail = true) : CovBad bad m (hi + tail.sum) := by
  simp only [checkCovBad, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hH, hinc⟩, hdiv⟩, hmask, hgreedy⟩ := h
  have hnd_all : (pref ++ tail).Nodup := isStrictInc_nodup _ hinc
  have hnd_p := List.nodup_append.mp hnd_all
  have hcov_pref : CovBadSet bad pref.toFinset hi := by
    intro x hx
    have hxm := hmask x (by have := hx.1; omega)
    have hbit : (subsetMask pref).testBit x = true := by
      rcases hxm with hmem | hb
      · exact absurd hmem hx.2
      · exact hb
    exact subsetMask_sound pref x hnd_p.1 hbit
  have hdisj : ∀ d ∈ tail, d ∉ pref.toFinset := by
    intro d hd hdp
    exact hnd_p.2.2 d (List.mem_toFinset.mp hdp) d hd rfl
  have hcov_all := checkGreedyBad_sound hH tail pref.toFinset hi hcov_pref hnd_p.2.1 hdisj hgreedy
  intro x hx
  obtain ⟨T, hT, hTs⟩ := hcov_all x hx
  refine ⟨T, hT.trans ?_, hTs⟩
  intro d hd
  have hmem : d ∈ pref ++ tail := by
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    exact List.mem_append.mpr hd
  obtain ⟨hmod, hlt⟩ := hdiv d hmem
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

def checkModCover (m p MB : ℕ) (bf : List ℕ) : Bool :=
  isStrictInc bf &&
  bf.all (fun d => Nat.beq (m % d) 0 && !(Nat.beq (d % p) 0)) &&
  let mask := subsetMask bf
  (List.range p).all (fun r =>
    (List.range (MB + 1)).any (fun x => Nat.beq (x % p) r && mask.testBit x))

lemma checkModCover_sound {m p MB : ℕ} {bf : List ℕ}
    (h : checkModCover m p MB bf = true) :
    (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB) := by
  simp only [checkModCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨⟨hinc, hdiv⟩, hcov⟩ := h
  have hnd : bf.Nodup := isStrictInc_nodup bf hinc
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨hmod, hnot⟩ := hdiv b (List.mem_toFinset.mp hb)
    refine ⟨Nat.dvd_of_mod_eq_zero hmod, ?_⟩
    intro hpb
    have h0 : b % p = 0 := Nat.mod_eq_zero_of_dvd hpb
    rw [h0] at hnot
    exact absurd hnot (by decide)
  · intro r hr
    obtain ⟨x, hxlt, hxr, hbit⟩ := hcov r hr
    obtain ⟨T, hT, hTs⟩ := subsetMask_sound bf x hnd hbit
    exact ⟨T, hT, by rw [hTs]; exact hxr, by omega⟩

lemma modCover_mul_right {m p MB : ℕ} {BF : Finset ℕ}
    (h : (∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)) (k : ℕ) :
    (∀ b ∈ BF, b ∣ m * k ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB) :=
  ⟨fun b hb => ⟨dvd_mul_of_dvd_left (h.1 b hb).1 k, (h.1 b hb).2⟩, h.2⟩

def checkBadProps (bad : List ℕ) (H step : ℕ) : Bool :=
  bad.all (fun b => Nat.ble b H) &&
  (List.range (H + 1)).all (fun a =>
    Nat.blt a step || (List.range (step + 1)).any (fun d => !(bad.elem (a - d))))

lemma checkBadProps_sound {bad : List ℕ} {H step : ℕ}
    (h : checkBadProps bad H step = true) :
    (∀ b ∈ bad, b ≤ H) ∧ (∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad) := by
  simp only [checkBadProps, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, List.elem_eq_mem,
    decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  intro a ha
  by_cases hle : a ≤ H
  · rcases h.2 a (by omega) with hlt | ⟨d, hdlt, hnot⟩
    · omega
    · exact ⟨d, by omega, hnot⟩
  · refine ⟨0, Nat.zero_le step, ?_⟩
    intro hmem
    have := h.1 (a - 0) hmem
    omega

/- ### Lifting lemmas for `CovBad` -/

lemma sum_image_mul_right {T : Finset ℕ} {q : ℕ} (hq : 0 < q) :
    (T.image (· * q)).sum id = T.sum id * q := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h)]
  simp only [id_eq, Finset.sum_mul]

lemma properDivisors_subset_mul {m k : ℕ} (_hm : 0 < m) (hk : 1 ≤ k) :
    m.properDivisors ⊆ (m * k).properDivisors := by
  intro d hd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd k,
    lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m hk)⟩

lemma properDivisors_image_mul {m k : ℕ} (hk : 0 < k) {T : Finset ℕ}
    (hT : T ⊆ m.properDivisors) :
    T.image (· * k) ⊆ (m * k).properDivisors := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hT hd)
  exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hdvd k, Nat.mul_lt_mul_of_pos_right hlt hk⟩

lemma disjoint_image_mul_of_not_dvd {A B : Finset ℕ} {p : ℕ} (hA : ∀ a ∈ A, ¬ p ∣ a) :
    Disjoint A (B.image (· * p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  exact hA (b * p) ha (dvd_mul_left p b)

lemma covBad_lift_same_prime_step {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    CovBad bad (m * p) (p * U) := by
  intro x hx
  by_cases hle : x ≤ U
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (properDivisors_subset_mul hm hp.pos), hTs⟩
  · obtain ⟨T1, hT1, hmod1, hle1⟩ := hmod (x % p) (Nat.mod_lt x hp.pos)
    set b := T1.sum id
    have hb_le_x : b ≤ x := by omega
    have hdvd : p ∣ (x - b) := by
      have h1 : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
      have h2 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
      have h3 : x - b = p * (x / p - b / p) := by
        have : b / p ≤ x / p := Nat.div_le_div_right hb_le_x
        rw [Nat.mul_sub_left_distrib]; omega
      exact ⟨x / p - b / p, h3⟩
    set a := (x - b) / p
    have hap : a * p = x - b := by
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : a = k := by dsimp [a]; rw [hk, Nat.mul_div_right k hp.pos]
      rw [hk_eq, mul_comm]; exact hk.symm
    have ha_lo : H + 1 ≤ a := by
      have : p * (H + 1) ≤ p * a := by rw [mul_comm p a]; omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have ha_hi : a ≤ U := by
      have : a * p ≤ U * p := by have hx1 := hx.1; rw [mul_comm] at hx1; omega
      exact Nat.le_of_mul_le_mul_right this hp.pos
    have ha_not : a ∉ bad := fun hm => by have := hH a hm; omega
    obtain ⟨T2, hT2, hTs2⟩ := hcov a ⟨ha_hi, ha_not⟩
    have hdisj : Disjoint T1 (T2.image (· * p)) :=
      disjoint_image_mul_of_not_dvd (fun d hd => (hBF d (hT1 hd)).2)
    have hT1_sub : T1 ⊆ (m * p).properDivisors := by
      intro d hd
      have hdm := (hBF d (hT1 hd)).1
      have hle_m : d ≤ m := Nat.le_of_dvd hm hdm
      have hp2 : 2 ≤ p := hp.two_le
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm p, by nlinarith⟩
    refine ⟨T1 ∪ T2.image (· * p),
      Finset.union_subset hT1_sub (properDivisors_image_mul hp.pos hT2), ?_⟩
    rw [Finset.sum_union hdisj, sum_image_mul_right hp.pos, hTs2]
    change b + a * p = x
    omega

lemma covBad_lift_same_prime_pow {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    ∀ k, CovBad bad (m * p ^ k) (p ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_same_prime_pow hp hm hcov hH hBF hmod hbound k
    have hmk : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos k)
    have hBFk : ∀ b ∈ BF, b ∣ m * p ^ k ∧ ¬ p ∣ b := fun b hb =>
      ⟨dvd_mul_of_dvd_left (hBF b hb).1 _, (hBF b hb).2⟩
    have hUk : U ≤ p ^ k * U := Nat.le_mul_of_pos_left U (pow_pos hp.pos k)
    have hstep := covBad_lift_same_prime_step hp hmk ih hH hBFk hmod (by omega)
    have hm_eq : m * p ^ k * p = m * p ^ (k + 1) := by rw [pow_succ]; ring
    have hU_eq : p * (p ^ k * U) = p ^ (k + 1) * U := by rw [pow_succ]; ring
    rw [hm_eq, hU_eq] at hstep
    exact hstep

lemma covBad_lift_same_prime_pow_of_check {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hpair : (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB))
    (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow hp hm hcov hH hpair.1 hpair.2 hbound k

lemma covBad_lift_same_prime_pow_of_chk {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hchk : checkModCover m p MB bf = true) (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow_of_check hp hm hcov hH (checkModCover_sound hchk) hbound k

lemma covBad_lift_new_prime_pow {bad : List ℕ} {H step m q U : ℕ}
    (hq : q.Prime) (hm : 0 < m) (hcop : Nat.Coprime m q)
    (hcov : CovBad bad m U)
    (hH : ∀ b ∈ bad, b ≤ H)
    (hrun : ∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad)
    (hstep : (step + 1) * q + H ≤ U) :
    ∀ k, CovBad bad (m * q ^ k) (q ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_new_prime_pow hq hm hcop hcov hH hrun hstep k
    intro x hx
    by_cases hle : x ≤ U
    · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
      exact ⟨T, hT.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1))), hTs⟩
    · have hq_pos : 0 < q := hq.pos
      have hx_hi : x ≤ q * (q ^ k * U) := by
        have h1 := hx.1; rw [pow_succ] at h1
        linarith only [h1, show q ^ k * q * U = q * (q ^ k * U) by ring]
      set a0 := (x - (H + 1)) / q
      have hdiv : a0 * q + (x - (H + 1)) % q = x - (H + 1) := by
        rw [mul_comm]; exact Nat.div_add_mod (x - (H + 1)) q
      have hmod := Nat.mod_lt (x - (H + 1)) hq_pos
      have ha0_ge : step + 1 ≤ a0 := by
        refine (Nat.le_div_iff_mul_le hq_pos).mpr ?_
        have : (step + 1) * q = step * q + q := by ring
        omega
      have ha0_le : a0 ≤ q ^ k * U := by
        have : a0 * q ≤ q * (q ^ k * U) := by omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_left this hq_pos
      obtain ⟨d, hd_le, ha_not⟩ := hrun a0 (by omega)
      set a := a0 - d
      have ha_le : a ≤ q ^ k * U := by omega
      have haq_le : a * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
      set r := x - a * q
      have hr_lo : H + 1 ≤ r := by omega
      have hr_hi : r ≤ U := by
        have hdq : d * q ≤ step * q := Nat.mul_le_mul_right q hd_le
        have hdiff : a * q + d * q = a0 * q := by
          dsimp [a]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have : (step + 1) * q = step * q + q := by ring
        omega
      have hr_not : r ∉ bad := fun hm => by have := hH r hm; omega
      obtain ⟨T1, hT1, hTs1⟩ := hcov r ⟨hr_hi, hr_not⟩
      obtain ⟨T2, hT2, hTs2⟩ := ih a ⟨ha_le, ha_not⟩
      have hdisj : Disjoint T1 (T2.image (· * q)) := by
        apply disjoint_image_mul_of_not_dvd
        intro y hy hqy
        have hym := (Nat.mem_properDivisors.mp (hT1 hy)).1
        have hq_m : q ∣ m := dvd_trans hqy hym
        have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hq_m dvd_rfl
        rw [hcop.gcd_eq_one] at h1
        exact hq.not_dvd_one h1
      have hT1_sub : T1 ⊆ (m * q ^ (k + 1)).properDivisors :=
        hT1.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1)))
      have hT2_sub : T2.image (· * q) ⊆ (m * q ^ (k + 1)).properDivisors := by
        have h := properDivisors_image_mul hq_pos hT2
        have hmeq : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
        rw [hmeq] at h; exact h
      refine ⟨T1 ∪ T2.image (· * q), Finset.union_subset hT1_sub hT2_sub, ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul_right hq_pos, hTs1, hTs2]
      dsimp [r]; omega

/- ## Section 2: Single `CovBad` base `675 = 3^3 * 5^2` and core helpers -/

def LIM5 : ℕ := 51 * 10 ^ 9

lemma powSum_ge_one (p e : ℕ) : 1 ≤ powSum p e := powSum_pos p e

lemma powSum_mono_right {p a b : ℕ} (hp : 1 ≤ p) (h : a ≤ b) : powSum p a ≤ powSum p b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, powSum]
    exact le_trans ih (le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_succ _))

lemma powSum_odd_mod2 {p : ℕ} (hp : p % 2 = 1) : ∀ e, powSum p e % 2 = (e + 1) % 2
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_odd_mod2 hp k
    rw [powSum, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

lemma powSum_step2 (p e : ℕ) : powSum p (e + 2) = powSum p e * (p * p) + p + 1 := by
  rw [powSum, powSum]; ring

lemma div_add_one_eq_of_bounds {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) (hhi : d * p < s + d) :
    p = s / d + 1 := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  have h1 : s / d < p := by
    by_contra hle
    have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
    omega
  have h2 : p < s / d + 2 := by
    by_contra hge
    have := Nat.mul_le_mul_left d (show s / d + 2 ≤ p by omega)
    have hex : d * (s / d + 2) = d * (s / d) + 2 * d := by ring
    omega
  omega

lemma div_add_one_le_of_lt {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) : s / d + 1 ≤ p := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  by_contra hlt
  have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
  omega

lemma le_div_add_one_of_mul_lt {M d p : ℕ} (hd : 0 < d) (hlt : d * (p - 1) < M) : p ≤ M / d + 1 := by
  have hdiv := Nat.div_add_mod M d
  have hmod := Nat.mod_lt M hd
  by_contra hgt
  have := Nat.mul_le_mul_left d (show M / d + 1 ≤ p - 1 by omega)
  have hex : d * (M / d + 1) = d * (M / d) + d := by ring
  omega

lemma unique_q_eq {w d q : ℕ} (hd : 0 < d) (h1 : d * q < 2 * w) (h2 : 2 * w < d * (q + 1)) :
    (2 * w) % d ≠ 0 ∧ q = 2 * w / d := by
  have hdiv := Nat.div_add_mod (2 * w) d
  have hmod := Nat.mod_lt (2 * w) hd
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, add_zero] at hdiv
    have ha : q < 2 * w / d := by
      by_contra hle; have := Nat.mul_le_mul_left d (show 2 * w / d ≤ q by omega); omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega
  · have ha : q ≤ 2 * w / d := by
      by_contra hlt
      have := Nat.mul_le_mul_left d (show 2 * w / d + 1 ≤ q by omega)
      have hex : d * (2 * w / d + 1) = d * (2 * w / d) + d := by ring
      omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega

lemma next_def_ge_of_d_mul_ge {w sw p e M : ℕ} (hp : 1 < p) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e))
    (hge : 2 * w ≤ (2 * w - sw) * p) (hM : M * (p - 1) < sw) :
    M ≤ 2 * (w * p ^ e) - sw * powSum p e := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  have hps := powSum_mul_sub_one hp e
  have hpow : p ^ (e + 1) = p ^ e * p := pow_succ p e
  have hex : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) +
      sw * (powSum p e * (p - 1)) = 2 * w * p ^ e * (p - 1) := by
    rw [Nat.sub_mul]
    have hle : sw * powSum p e * (p - 1) ≤ 2 * (w * p ^ e) * (p - 1) :=
      Nat.mul_le_mul_right _ (le_of_lt hdef)
    have h1 : sw * (powSum p e * (p - 1)) = sw * powSum p e * (p - 1) := by ring
    have h2 : 2 * (w * p ^ e) * (p - 1) = 2 * w * p ^ e * (p - 1) := by ring
    rw [h1, ← h2, Nat.sub_add_cancel hle]
  have h3 : 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e = 2 * w * p ^ e * p := by
    have hp1 : (p - 1) + 1 = p := by omega
    calc 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e
        = 2 * w * p ^ e * ((p - 1) + 1) := by ring
      _ = 2 * w * p ^ e * p := by rw [hp1]
  have h4 : sw * (powSum p e * (p - 1)) + sw = sw * (p ^ e * p) := by
    calc sw * (powSum p e * (p - 1)) + sw
        = sw * (powSum p e * (p - 1) + 1) := by ring
      _ = sw * p ^ (e + 1) := by rw [hps]
      _ = sw * (p ^ e * p) := by rw [hpow]
  have h5 : 2 * w * p ^ e * p = sw * (p ^ e * p) + (d * p) * p ^ e := by
    have : 2 * w * p ^ e * p = (sw + d) * p ^ e * p := by rw [← hw]
    rw [this]; ring
  have h6 : 2 * w * p ^ e ≤ (d * p) * p ^ e := Nat.mul_le_mul_right _ hge
  have h7 : sw ≤ (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) := by omega
  by_contra hlt
  have h8 : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) ≤ M * (p - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma prime_not_dvd_small {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp (Nat.dvd_of_mod_eq_zero h); omega


def MOD210_COP_1 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def MOD210_COP_2 : List ℕ :=
  [107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191,
   193, 197, 199, 209]

def MOD210_COP : List ℕ := MOD210_COP_1 ++ MOD210_COP_2

lemma mod210_cop_mem {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_COP := by
  have hchk : (List.range 210).all (fun k =>
      if k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0 then k ∈ MOD210_COP else true) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  have h2' : r % 2 = 1 := by omega
  have hc : (r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0) = true := by
    simp [h2', h3, h5, h7]
  rw [hc] at h
  simpa using h

lemma mod210_cop_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : p % 210 ∈ MOD210_COP := by
  have hns := prime_not_dvd_small hp h7
  exact mod210_cop_mem (Nat.mod_lt p (by decide))
    (by have := hns.1; omega) (by have := hns.2.1; omega)
    (by have := hns.2.2.1; omega) (by have := hns.2.2.2; omega)

/- ## Section 3: `CovBad` base `69069 = 3 * 7 * 11 * 13 * 23` (`U = 59945`, `step = 2`) -/

def BADBASE : List ℕ := [2, 5, 6, 9]

lemma ok_props_bad : checkBadProps BADBASE 9 2 = true := by decide
lemma bad_le : ∀ b ∈ BADBASE, b ≤ 9 := (checkBadProps_sound ok_props_bad).1
lemma bad_run : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BADBASE := (checkBadProps_sound ok_props_bad).2

lemma ok_cov_base :
    checkCovBad BADBASE 9 69069 69 [1, 3, 7, 11, 13, 21, 23] [33, 39, 69, 77, 91, 143, 161, 231, 253, 273, 299, 429, 483, 759, 897, 1001, 1771, 2093, 3003, 3289, 5313, 6279, 9867, 23023] = true := by
  decide +kernel

lemma covBad_base : CovBad BADBASE 69069 59945 := by
  have h := covBad_of_check ok_cov_base
  have hu : 69 + ([33, 39, 69, 77, 91, 143, 161, 231, 253, 273, 299, 429, 483, 759, 897, 1001, 1771, 2093, 3003, 3289, 5313, 6279, 9867, 23023] : List ℕ).sum = 59945 := by decide
  rwa [hu] at h

lemma ok_mod_7 : checkModCover 69069 7 28 [1, 3, 11, 13] = true := by decide +kernel
lemma ok_mod_11 : checkModCover 69069 11 24 [1, 3, 7, 13] = true := by decide +kernel
lemma ok_mod_13 : checkModCover 69069 13 22 [1, 3, 7, 11] = true := by decide +kernel
lemma ok_mod_23 : checkModCover 69069 23 56 [1, 3, 7, 11, 13, 21] = true := by decide +kernel

lemma covBad_lift_base (e2 e3 e4 e5 : ℕ) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) :
    CovBad BADBASE (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5)
      (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * 59945) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 69069)
    covBad_base bad_le ok_mod_7 (by decide : 7 * (9 + 1) + 28 ≤ 59945 + 1) (e2 - 1)
  have hm1_pos : 0 < 69069 * 7 ^ (e2 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 59945 ≤ 7 ^ (e2 - 1) * 59945 := Nat.le_mul_of_pos_left 59945 (pow_pos (by decide) _)
  have hp11 := checkModCover_sound ok_mod_11
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 11) hm1_pos h1 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (hp11.1 b hb).1 _, (hp11.1 b hb).2⟩) hp11.2 (by omega) (e3 - 1)
  have hm2_pos : 0 < 69069 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hU2_ge : 59945 ≤ 11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 59945) :=
    le_trans hU1_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hp13 := checkModCover_sound ok_mod_13
  have h3 := covBad_lift_same_prime_pow (by decide : Nat.Prime 13) hm2_pos h2 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp13.1 b hb).1 _) _, (hp13.1 b hb).2⟩)
    hp13.2 (by omega) (e4 - 1)
  have hm3_pos : 0 < 69069 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) := Nat.mul_pos hm2_pos (pow_pos (by decide) _)
  have hU3_ge : 59945 ≤ 13 ^ (e4 - 1) * (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 59945)) :=
    le_trans hU2_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hp23 := checkModCover_sound ok_mod_23
  have h4 := covBad_lift_same_prime_pow (by decide : Nat.Prime 23) hm3_pos h3 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp23.1 b hb).1 _) _) _, (hp23.1 b hb).2⟩)
    hp23.2 (by omega) (e5 - 1)
  have hm : 69069 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 := by
    have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    have h11p : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have h13p : 13 ^ 1 * 13 ^ (e4 - 1) = 13 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
    have h23p : 23 ^ 1 * 23 ^ (e5 - 1) = 23 ^ e5 := by rw [← pow_add, Nat.add_sub_cancel' he5]
    calc 69069 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1)
        = 3 ^ 1 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * (13 ^ 1 * 13 ^ (e4 - 1)) * (23 ^ 1 * 23 ^ (e5 - 1)) := by ring
      _ = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 := by rw [h7p, h11p, h13p, h23p]
  have hU : 23 ^ (e5 - 1) * (13 ^ (e4 - 1) * (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 59945))) =
      7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * 59945 := by ring
  rwa [hm, hU] at h4

/- ## Section 4: Parameterized pure-`ℕ` kernel checker (`rem = 3`, `E ∈ {2, 6}`) -/

def PRIMES_E4HI : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

def hasSmallFactor (p : ℕ) : Bool :=
  Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 || Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 || Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 || Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0

def hasKillBase (p6 s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 13) 0 || Nat.beq (s % 23) 0 || Nat.beq (s % p6) 0

def checkE9Pow (p6 w8 s8 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe9, s9p =>
    if Nat.ble LIMIT (w8 * pe9) then true
    else if Nat.blt (2 * w8 * pe9) (s8 * s9p) then
      hasKillBase p6 s9p ||
        (!Nat.beq (s8 * s9p - 2 * w8 * pe9) 2 && !Nat.beq (s8 * s9p - 2 * w8 * pe9) 6)
    else
      checkE9Pow p6 w8 s8 q fuel (pe9 * q) (s9p * q + 1)

def checkE9One (p6 w8 s8 p8 d8 E : ℕ) : Bool :=
  if Nat.ble s8 E || !Nat.beq ((s8 - E) % d8) 0 then true
  else
    let q := (s8 - E) / d8
    Nat.ble q p8 || Nat.ble LIMIT (w8 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      hasKillBase p6 (q + 1)

def checkW8 (p6 p8 w8 s8 : ℕ) : Bool :=
  if Nat.ble (2 * w8) s8 then true
  else
    let d8 := 2 * w8 - s8
    if Nat.ble d8 9 then false
    else
      let ok1 := checkE9One p6 w8 s8 p8 d8 2 && checkE9One p6 w8 s8 p8 d8 6
      let ok2 :=
        if Nat.ble LIMIT (w8 * p8 * p8) || Nat.beq ((2 * w8) % d8) 0 then true
        else
          let q := (2 * w8) / d8
          if Nat.ble q p8 || Nat.ble LIMIT (w8 * q * q) then true
          else checkE9Pow p6 w8 s8 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP8Pow (p6 w7 s7 p8 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8 * (p8 + 2)) then true
    else
      let okCur :=
        if hasKillBase p6 s8p then true
        else
          let w8 := w7 * pe8
          let s8 := s7 * s8p
          if Nat.ble (2 * w8) s8 then true else checkW8 p6 p8 w8 s8
      okCur && checkP8Pow p6 w7 s7 p8 fuel (pe8 * p8) (s8p * p8 + 1)

def checkP8 (p6 w7 s7 lo8 ub8 p8 : ℕ) : Bool :=
  if Nat.blt p8 lo8 || Nat.blt ub8 p8 || Nat.ble LIMIT (w7 * p8 * (p8 + 2)) || hasSmallFactor p8 then true
  else if Nat.ble (s7 * p8 * (p8 + 2)) (2 * w7 * (p8 - 1) * (p8 + 1)) then true
  else checkP8Pow p6 w7 s7 p8 7 p8 (p8 + 1)

def checkB8Loop (p6 w7 s7 lo8 ub8 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b8 =>
    if Nat.blt ub8 b8 || Nat.ble LIMIT (w7 * b8 * (b8 + 2)) then true
    else
      MOD210_COP.all (fun r8 => checkP8 p6 w7 s7 lo8 ub8 (b8 + r8)) &&
      checkB8Loop p6 w7 s7 lo8 ub8 fuel (b8 + 210)

def checkW7 (p6 p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    let b := s7 / d7 + 1
    let lo8 := if Nat.ble (p7 + 2) b then b else p7 + 2
    let ub8 := (2 * s7) / d7 + 1
    let b8_0 := (lo8 / 210) * 210
    checkB8Loop p6 w7 s7 lo8 ub8 20 b8_0

def checkP7Pow (p6 w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2) * (p7 + 4)) then true
    else
      let okCur :=
        if hasKillBase p6 s7p then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 p6 p7 w7 s7
      okCur && checkP7Pow p6 w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (p6 w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2) * (p7 + 4)) || hasSmallFactor p7 then true
  else if Nat.ble (s6 * p7 * (p7 + 2) * (p7 + 4)) (2 * w6 * (p7 - 1) * (p7 + 1) * (p7 + 3)) then true
  else checkP7Pow p6 w6 s6 p7 7 p7 (p7 + 1)

def checkB7Loop (p6 w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2) * (b7 + 4)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 p6 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop p6 w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (p6 nxt7 w6 s6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble nxt7 b then b else nxt7
    let ub7 := (3 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop p6 w6 s6 lo7 ub7 3 b7_0

def checkE6Loop (p6 nxt7 w5 s5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * nxt7 * (nxt7 + 2) * (nxt7 + 4)) then true
    else
      let okCur :=
        if hasKillBase p6 s6p then true
        else checkW6 p6 nxt7 (w5 * pe6) (s5 * s6p)
      okCur && checkE6Loop p6 nxt7 w5 s5 fuel (pe6 * p6) (s6p * p6 + 1)

def checkE5Loop (p6 nxt7 w4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * p6 * nxt7 * (nxt7 + 2) * (nxt7 + 4)) then true
    else
      let okCur :=
        if hasKillBase p6 s5p then true
        else checkE6Loop p6 nxt7 (w4 * pe5) (s4 * s5p) 8 p6 (p6 + 1)
      okCur && checkE5Loop p6 nxt7 w4 s4 fuel (pe5 * 23) (s5p * 23 + 1)

def checkE3Loop (p13 s13 p6 nxt7 w2 s2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * p13 * 23 * p6 * nxt7 * (nxt7 + 2) * (nxt7 + 4)) then true
    else
      let okCur :=
        if hasKillBase p6 s3p then true
        else checkE5Loop p6 nxt7 (w2 * pe3 * p13) (s2 * s3p * s13) 9 23 24
      okCur && checkE3Loop p13 s13 p6 nxt7 w2 s2 fuel (pe3 * 11) (s3p * 11 + 1)

def checkP6List (p13 s13 w2 s2 ps7 : ℕ) (ps : List ℕ) : Bool :=
  ps.all (fun p6 => hasKillBase p6 ps7 || checkE3Loop p13 s13 p6 (p6 + 2) w2 s2 11 11 12)

/- ### Soundness of the checker -/

lemma hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (hp_gt : 31 < p) :
    hasSmallFactor p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hd : ∀ q : ℕ, q.Prime → q < p → Nat.beq (p % q) 0 = false := by
    intro q hq hlt
    cases h : Nat.beq (p % q) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) (nd q hq hlt)
  simp [hasSmallFactor, hd 2 (by decide) (by omega), hd 3 (by decide) (by omega), hd 5 (by decide) (by omega), hd 7 (by decide) (by omega), hd 11 (by decide) (by omega), hd 13 (by decide) (by omega), hd 17 (by decide) (by omega), hd 19 (by decide) (by omega), hd 23 (by decide) (by omega), hd 29 (by decide) (by omega), hd 31 (by decide) (by omega)]

lemma hasKillBase_false {p6 s : ℕ} (h7 : ¬ 7 ∣ s) (h11 : ¬ 11 ∣ s) (h13 : ¬ 13 ∣ s) (h23 : ¬ 23 ∣ s) (h6 : ¬ p6 ∣ s) :
    hasKillBase p6 s = false := by
  have mk : ∀ q : ℕ, ¬ q ∣ s → Nat.beq (s % q) 0 = false := by
    intro q hq
    cases hb : Nat.beq (s % q) 0
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) hq
  simp [hasKillBase, mk 7 h7, mk 11 h11, mk 13 h13, mk 23 h23, mk p6 h6]

lemma checkE9Pow_sound : ∀ (fuel : ℕ) {p6 w8 s8 q k : ℕ},
    1 ≤ q → checkE9Pow p6 w8 s8 q fuel (q ^ k) (powSum q k) = true →
    ∀ e9, k ≤ e9 → w8 * q ^ e9 < LIMIT →
    2 * (w8 * q ^ e9) < s8 * powSum q e9 →
    (∀ j, j < e9 → s8 * powSum q j < 2 * (w8 * q ^ j)) →
    hasKillBase p6 (powSum q e9) = false →
    ¬ (s8 * powSum q e9 - 2 * (w8 * q ^ e9) = 2 ∨ s8 * powSum q e9 - 2 * (w8 * q ^ e9) = 6)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE9Pow] at h
  | fuel + 1, p6, w8, s8, q, k, hq1, h, e9, hke, hlim, hab, hprev, hkill, hE => by
    simp only [checkE9Pow] at h
    have hlim_k : w8 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w8 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e9 = k
    · subst heq
      have hblt : Nat.blt (2 * w8 * q ^ e9) (s8 * powSum q e9) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte, hkill, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w8 * q ^ e9 = 2 * (w8 * q ^ e9) := by ring
      rw [hmul] at h
      rcases h with ⟨h2, h6⟩
      rcases hE with hE | hE
      · rw [hE] at h2; simp at h2
      · rw [hE] at h6; simp at h6
    · have hdef_k := hprev k (by omega)
      have hblt : Nat.blt (2 * w8 * q ^ k) (s8 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE9Pow p6 w8 s8 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE9Pow_sound fuel hq1 hnext e9 (by omega) hlim hab hprev hkill hE

lemma checkE9One_sound {p6 w8 s8 p8 p9 E : ℕ}
    (hp9 : p9.Prime) (hp9_gt7 : 7 < p9) (hp89 : p8 < p9)
    (hs8_hi : E < s8) (hdef8 : s8 < 2 * w8) (hlim : w8 * p9 < LIMIT)
    (hab : 2 * (w8 * p9) < s8 * (p9 + 1))
    (hE_eq : s8 * (p9 + 1) - 2 * (w8 * p9) = E)
    (hkill9 : hasKillBase p6 (p9 + 1) = false)
    (hchk : checkE9One p6 w8 s8 p8 (2 * w8 - s8) E = true) : False := by
  set d8 := 2 * w8 - s8
  have hd8_pos : 0 < d8 := by omega
  have hmul : d8 * p9 = s8 - E := by
    have hsum : d8 * p9 + s8 * p9 = 2 * w8 * p9 := by
      have : d8 + s8 = 2 * w8 := by omega
      calc d8 * p9 + s8 * p9 = (d8 + s8) * p9 := by ring
        _ = 2 * w8 * p9 := by rw [this]
    have hmul2 : s8 * (p9 + 1) = s8 * p9 + s8 := by ring
    have h2w : 2 * (w8 * p9) = 2 * w8 * p9 := by ring
    omega
  have hmod : (s8 - E) % d8 = 0 := by rw [← hmul, Nat.mul_mod_right]
  have hdiv : (s8 - E) / d8 = p9 := by rw [← hmul, Nat.mul_div_cancel_left p9 hd8_pos]
  simp only [checkE9One] at hchk
  rw [ble_false hs8_hi, hmod] at hchk
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have h2 : Nat.beq (p9 % 2) 0 = false := by
    cases hb : Nat.beq (p9 % 2) 0; · rfl
    · have := (Nat.dvd_prime hp9).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h3 : Nat.beq (p9 % 3) 0 = false := by
    cases hb : Nat.beq (p9 % 3) 0; · rfl
    · have := (Nat.dvd_prime hp9).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h5 : Nat.beq (p9 % 5) 0 = false := by
    cases hb : Nat.beq (p9 % 5) 0; · rfl
    · have := (Nat.dvd_prime hp9).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h7 : Nat.beq (p9 % 7) 0 = false := by
    cases hb : Nat.beq (p9 % 7) 0; · rfl
    · have := (Nat.dvd_prime hp9).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  rw [ble_false hp89, ble_false hlim, h2, h3, h5, h7, hkill9] at hchk
  simp at hchk

lemma checkW8_d8_ge {p6 p8 w8 s8 : ℕ} (hdef8 : s8 < 2 * w8) (hchk : checkW8 p6 p8 w8 s8 = true) :
    10 ≤ 2 * w8 - s8 := by
  simp only [checkW8] at hchk
  rw [ble_false hdef8] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w8 - s8 ≤ 9 := by omega
  rw [Nat.ble_eq_true_of_le hle] at hchk; simp at hchk

lemma checkW8_elim_sound {p6 p8 w8 s8 p9 e9 : ℕ}
    (hp9 : p9.Prime) (hp89 : p8 < p9) (hp9_gt7 : 7 < p9) (he9 : 1 ≤ e9)
    (hs8_hi : 6 < s8) (hdef8 : s8 < 2 * w8)
    (hlim : w8 * p9 ^ e9 < LIMIT)
    (hab : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hprev : ∀ j, j < e9 → s8 * powSum p9 j < 2 * (w8 * p9 ^ j))
    (hkill : hasKillBase p6 (powSum p9 e9) = false)
    (hchk : checkW8 p6 p8 w8 s8 = true)
    (hE : s8 * powSum p9 e9 - 2 * (w8 * p9 ^ e9) = 2 ∨ s8 * powSum p9 e9 - 2 * (w8 * p9 ^ e9) = 6) : False := by
  have hd_ge : 10 ≤ 2 * w8 - s8 := checkW8_d8_ge hdef8 hchk
  simp only [checkW8] at hchk
  rw [ble_false hdef8] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d8 := 2 * w8 - s8
  rw [ble_false (by omega : 9 < d8)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd_pos : 0 < d8 := by omega
  by_cases he1 : e9 = 1
  · subst he1
    have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
    rw [hps1] at hkill hE hab
    rw [pow_one] at hlim hE hab
    rcases hchk.1 with ⟨h2, h6⟩
    rcases hE with hE | hE
    · exact checkE9One_sound hp9 hp9_gt7 hp89 (by omega : 2 < s8) hdef8 hlim hab hE hkill h2
    · exact checkE9One_sound hp9 hp9_gt7 hp89 (by omega : 6 < s8) hdef8 hlim hab hE hkill h6
  · have he2 : 2 ≤ e9 := by omega
    have huq : d8 * p9 < 2 * w8 ∧ 2 * w8 < d8 * (p9 + 1) :=
      unique_q_bounds hp9 he2 hdef8 hab (hprev (e9 - 1) (by omega))
    obtain ⟨hmod_ne, hq_eq⟩ := unique_q_eq hd_pos huq.1 huq.2
    have hlim_q2 : w8 * p9 * p9 < LIMIT := by
      have h1 : p9 * p9 ≤ p9 ^ e9 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp9.pos he2
      have h2 := Nat.mul_le_mul_left w8 h1
      linarith only [h2, hlim, show w8 * p9 * p9 = w8 * (p9 * p9) by ring]
    have hlim_p8 : w8 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p9 * p9 := Nat.mul_le_mul (le_of_lt hp89) (le_of_lt hp89)
      have h2 := Nat.mul_le_mul_left w8 h1
      linarith only [h2, hlim_q2, show w8 * p8 * p8 = w8 * (p8 * p8) by ring, show w8 * p9 * p9 = w8 * (p9 * p9) by ring]
    have h2 := hchk.2
    have hc1 : (Nat.ble LIMIT (w8 * p8 * p8) || Nat.beq ((2 * w8) % d8) 0) = false := by
      simp [ble_false hlim_p8, beq_false hmod_ne]
    rw [hc1] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ← hq_eq] at h2
    have hc2 : (Nat.ble p9 p8 || Nat.ble LIMIT (w8 * p9 * p9)) = false := by
      simp [ble_false hp89, ble_false hlim_q2]
    rw [hc2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE9Pow p6 w8 s8 p9 5 (p9 ^ 2) (powSum p9 2) = true := by
      have ha : p9 ^ 2 = p9 * p9 := by ring
      have hb : powSum p9 2 = p9 * p9 + p9 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE9Pow_sound 5 hp9.pos hstart e9 he2 hlim hab hprev hkill hE

lemma checkP8Pow_sound : ∀ (fuel : ℕ) {p6 w7 s7 p8 k : ℕ},
    1 ≤ p8 → checkP8Pow p6 w7 s7 p8 fuel (p8 ^ k) (powSum p8 k) = true →
    ∀ e8, k ≤ e8 → w7 * p8 ^ e8 * (p8 + 2) < LIMIT →
    s7 * powSum p8 e8 < 2 * (w7 * p8 ^ e8) →
    hasKillBase p6 (powSum p8 e8) = false →
    checkW8 p6 p8 (w7 * p8 ^ e8) (s7 * powSum p8 e8) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP8Pow] at h
  | fuel + 1, p6, w7, s7, p8, k, hp8, h, e8, hke, hlim, hdef, hkill => by
    simp only [checkP8Pow] at h
    have hlim_k : w7 * p8 ^ k * (p8 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p8 + 2) (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hp8 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e8 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP8Pow p6 w7 s7 p8 fuel (p8 ^ (k + 1)) (powSum p8 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP8Pow_sound fuel hp8 hnext e8 (by omega) hlim hdef hkill

lemma checkB8Loop_sound : ∀ (fuel : ℕ) {p6 w7 s7 lo8 ub8 b8 : ℕ},
    b8 % 210 = 0 → checkB8Loop p6 w7 s7 lo8 ub8 fuel b8 = true →
    ∀ {p8 : ℕ}, p8.Prime → 7 < p8 → lo8 ≤ p8 → p8 ≤ ub8 → b8 ≤ p8 →
    w7 * p8 * (p8 + 2) < LIMIT → checkP8 p6 w7 s7 lo8 ub8 p8 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB8Loop] at h
  | fuel + 1, p6, w7, s7, lo8, ub8, b8, hmod, h, p8, hp8, hp8_gt7, hlo, hub, hb8, hlim => by
    simp only [checkB8Loop] at h
    have h1 : b8 ≤ ub8 := le_trans hb8 hub
    have h2 : w7 * b8 * (b8 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w7 hb8) (by omega)) hlim
    rw [blt_false h1, ble_false h2] at h
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p8 < b8 + 210
    · have hr : p8 - b8 ∈ MOD210_COP := by
        have hrm : p8 - b8 = p8 % 210 := by omega
        rw [hrm]; exact mod210_cop_of_prime hp8 hp8_gt7
      have := List.all_eq_true.mp h.1 (p8 - b8) hr
      have hadd : b8 + (p8 - b8) = p8 := by omega
      rwa [hadd] at this
    · exact checkB8Loop_sound fuel (by omega) h.2 hp8 hp8_gt7 hlo hub (by omega) hlim

lemma checkW7_sound {p6 p7 w7 s7 p8 e8 p9 e9 : ℕ}
    (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp8_gt : 31 < p8) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hdef7 : s7 < 2 * w7) (hdef8 : s7 * powSum p8 e8 < 2 * (w7 * p8 ^ e8))
    (hlim : w7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8 * p9 ^ e9) < s7 * powSum p8 e8 * powSum p9 e9)
    (hkill8 : hasKillBase p6 (powSum p8 e8) = false)
    (hchk : checkW7 p6 p7 w7 s7 = true) :
    checkW8 p6 p8 (w7 * p8 ^ e8) (s7 * powSum p8 e8) = true := by
  set d7 := 2 * w7 - s7
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd7_pos : 0 < d7 := by omega
  have hlo8_div : s7 / d7 + 1 ≤ p8 :=
    div_add_one_le_of_lt hd7_pos (deficient_lower_p hp8.pos he8 hdef7 hdef8)
  set lo8 := if Nat.ble (p7 + 2) (s7 / d7 + 1) then s7 / d7 + 1 else p7 + 2
  have hlo8 : lo8 ≤ p8 := by dsimp only [lo8]; split_ifs <;> omega
  have hab2 : 2 * w7 * (p8 - 1) * (p8 + 1) < s7 * p8 * (p8 + 2) := by
    have h0 := ab_tail2 hp8.one_lt hp9.one_lt hp8.one_lt (by omega : 1 < p8 + 2) le_rfl hp89 hab
    have ha : (p8 + 2) - 1 = p8 + 1 := by omega
    simpa [ha] using h0
  have hub8 : p8 ≤ (2 * s7) / d7 + 1 :=
    le_div_add_one_of_mul_lt hd7_pos (d_bound_tail2 hdef7 (by omega) hab2)
  have hb8_le : (lo8 / 210) * 210 ≤ p8 := by have := Nat.div_mul_le_self lo8 210; omega
  have hlim8e : w7 * p8 ^ e8 * (p8 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w7 * p8 ^ e8)
      (le_trans hp89 (Nat.le_self_pow (n := e9) (by omega) p9))) hlim
  have hlim8 : w7 * p8 * (p8 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p8 + 2)
      (Nat.mul_le_mul_left w7 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim8e
  have hmod0 : ((lo8 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp8_chk := checkB8Loop_sound 20 hmod0 hchk hp8 (by omega) hlo8 hub8 hb8_le hlim8
  simp only [checkP8] at hp8_chk
  have hf : (Nat.blt p8 lo8 || Nat.blt ((2 * s7) / d7 + 1) p8 ||
      Nat.ble LIMIT (w7 * p8 * (p8 + 2)) || hasSmallFactor p8) = false := by
    simp [blt_false hlo8, blt_false hub8, ble_false hlim8, hasSmallFactor_false_of_prime hp8 hp8_gt]
  rw [hf] at hp8_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp8_chk
  rw [ble_false hab2] at hp8_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp8_chk
  have hstart : checkP8Pow p6 w7 s7 p8 7 (p8 ^ 1) (powSum p8 1) = true := by
    simpa [pow_one, powSum] using hp8_chk
  exact checkP8Pow_sound 7 hp8.pos hstart e8 he8 hlim8e hdef8 hkill8

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {p6 w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkP7Pow p6 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) * (p7 + 4) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    hasKillBase p6 (powSum p7 e7) = false →
    checkW7 p6 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, p6, w6, s6, p7, k, hp7, h, e7, hke, hlim, hdef, hkill => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) * (p7 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 4) (Nat.mul_le_mul_right (p7 + 2)
        (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP7Pow p6 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hnext e7 (by omega) hlim hdef hkill

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {p6 w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop p6 w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) * (p7 + 4) < LIMIT → checkP7 p6 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, p6, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_gt7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have h1 : b7 ≤ ub7 := le_trans hb7 hub
    have h2 : w6 * b7 * (b7 + 2) * (b7 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w6 hb7) (by omega)) (by omega)) hlim
    rw [blt_false h1, ble_false h2] at h
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p7 < b7 + 210
    · have hr : p7 - b7 ∈ MOD210_COP := by
        have hrm : p7 - b7 = p7 % 210 := by omega
        rw [hrm]; exact mod210_cop_of_prime hp7 hp7_gt7
      have := List.all_eq_true.mp h.1 (p7 - b7) hr
      have hadd : b7 + (p7 - b7) = p7 := by omega
      rwa [hadd] at this
    · exact checkB7Loop_sound fuel (by omega) h.2 hp7 hp7_gt7 hlo hub (by omega) hlim

lemma get_checkW7_of_w6 {p6 nxt7 w6 s6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_gt : 31 < p7) (hp7_lo : nxt7 ≤ p7)
    (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hdef6 : s6 < 2 * w6)
    (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7 : ¬ 7 ∣ s6 * powSum p7 e7) (hnot11 : ¬ 11 ∣ s6 * powSum p7 e7) (hnot13 : ¬ 13 ∣ s6 * powSum p7 e7)
    (hnot23 : ¬ 23 ∣ s6 * powSum p7 e7) (hnot6 : ¬ p6 ∣ s6 * powSum p7 e7)
    (hchk : checkW6 p6 nxt7 w6 s6 = true) :
    checkW7 p6 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  have hkill7 : hasKillBase p6 (powSum p7 e7) = false :=
    hasKillBase_false (fun h => hnot7 (dvd_mul_of_dvd_right h _)) (fun h => hnot11 (dvd_mul_of_dvd_right h _))
      (fun h => hnot13 (dvd_mul_of_dvd_right h _)) (fun h => hnot23 (dvd_mul_of_dvd_right h _)) (fun h => hnot6 (dvd_mul_of_dvd_right h _))
  set d6 := 2 * w6 - s6
  simp only [checkW6] at hchk
  rw [ble_false hdef6] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble nxt7 (s6 / d6 + 1) then s6 / d6 + 1 else nxt7
  have hlo7 : lo7 ≤ p7 := by dsimp only [lo7]; split_ifs <;> omega
  have hab3 : 2 * w6 * (p7 - 1) * (p7 + 1) * (p7 + 3) < s6 * p7 * (p7 + 2) * (p7 + 4) := by
    have h0 := ab_tail3 hp7.one_lt hp8.one_lt hp9.one_lt hp7.one_lt (by omega : 1 < p7 + 2) (by omega : 1 < p7 + 4)
      le_rfl hp78 (by omega : p7 + 4 ≤ p9) hab
    have ha1 : (p7 + 2) - 1 = p7 + 1 := by omega
    have ha2 : (p7 + 4) - 1 = p7 + 3 := by omega
    simpa [ha1, ha2] using h0
  have hub7 : p7 ≤ (3 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail3 hdef6 (by omega) hab3)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by have := Nat.div_mul_le_self lo7 210; omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) * (p7 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8)))
      (le_trans (by omega : p7 + 4 ≤ p9) (Nat.le_self_pow (n := e9) (by omega) p9))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) * (p7 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 4) (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7)))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 3 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((3 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2) * (p7 + 4)) || hasSmallFactor p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor_false_of_prime hp7 hp7_gt]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  rw [ble_false hab3] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow p6 w6 s6 p7 7 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 7 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

lemma checkE6Loop_sound : ∀ (fuel : ℕ) {p6 nxt7 w5 s5 k : ℕ},
    0 < p6 → checkE6Loop p6 nxt7 w5 s5 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 →
    w5 * p6 ^ e6 * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT →
    hasKillBase p6 (powSum p6 e6) = false →
    checkW6 p6 nxt7 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkE6Loop] at h
  | fuel + 1, p6, nxt7, w5, s5, k, hp6pos, h, e6, hke, hlim, hk6 => by
    simp only [checkE6Loop] at h
    have hlim_k : w5 * p6 ^ k * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (nxt7 + 4) (Nat.mul_le_mul_right (nxt7 + 2)
        (Nat.mul_le_mul_right nxt7 (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6pos hke))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq; have h1 := h.1; rw [hk6] at h1; simpa using h1
    · have hnext : checkE6Loop p6 nxt7 w5 s5 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE6Loop_sound fuel hp6pos hnext e6 (by omega) hlim hk6

lemma checkE5Loop_sound : ∀ (fuel : ℕ) {p6 nxt7 w4 s4 k : ℕ},
    0 < p6 → checkE5Loop p6 nxt7 w4 s4 fuel (23 ^ k) (powSum 23 k) = true →
    ∀ e5 e6, k ≤ e5 → 1 ≤ e6 →
    w4 * 23 ^ e5 * p6 ^ e6 * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT →
    hasKillBase p6 (powSum 23 e5) = false → hasKillBase p6 (powSum p6 e6) = false →
    checkW6 p6 nxt7 (w4 * 23 ^ e5 * p6 ^ e6) (s4 * powSum 23 e5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE5Loop] at h
  | fuel + 1, p6, nxt7, w4, s4, k, hp6pos, h, e5, e6, hke, he6, hlim, hk5, hk6 => by
    simp only [checkE5Loop] at h
    have hlim_k : w4 * 23 ^ k * p6 * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT := by
      have h5 : 23 ^ k ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide) hke
      have h6 : p6 ≤ p6 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) p6
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (nxt7 + 4) (Nat.mul_le_mul_right (nxt7 + 2)
        (Nat.mul_le_mul_right nxt7 (Nat.mul_le_mul (Nat.mul_le_mul_left w4 h5) h6)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5 = k
    · subst heq; have h1 := h.1; rw [hk5] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hstart : checkE6Loop p6 nxt7 (w4 * 23 ^ e5) (s4 * powSum 23 e5) 8 (p6 ^ 1) (powSum p6 1) = true := by simpa [pow_one, powSum] using h1
      exact checkE6Loop_sound 8 hp6pos hstart e6 he6 hlim hk6
    · have hnext : checkE5Loop p6 nxt7 w4 s4 fuel (23 ^ (k + 1)) (powSum 23 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE5Loop_sound fuel hp6pos hnext e5 e6 (by omega) he6 hlim hk5 hk6

lemma checkE3Loop_sound : ∀ (fuel : ℕ) {e4 p6 nxt7 w2 s2 k : ℕ},
    0 < p6 → checkE3Loop (13 ^ e4) (powSum 13 e4) p6 nxt7 w2 s2 fuel (11 ^ k) (powSum 11 k) = true →
    ∀ e3 e5 e6, k ≤ e3 → 1 ≤ e5 → 1 ≤ e6 →
    w2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT →
    hasKillBase p6 (powSum 11 e3) = false → hasKillBase p6 (powSum 23 e5) = false → hasKillBase p6 (powSum p6 e6) = false →
    checkW6 p6 nxt7 (w2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6)
      (s2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [checkE3Loop] at h
  | fuel + 1, e4, p6, nxt7, w2, s2, k, hp6pos, h, e3, e5, e6, hke, he5, he6, hlim, hk3, hk5, hk6 => by
    simp only [checkE3Loop] at h
    have hlim_k : w2 * 11 ^ k * 13 ^ e4 * 23 * p6 * nxt7 * (nxt7 + 2) * (nxt7 + 4) < LIMIT := by
      have h3 : 11 ^ k ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) hke
      have h5 : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
      have h6 : p6 ≤ p6 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) p6
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (nxt7 + 4) (Nat.mul_le_mul_right (nxt7 + 2)
        (Nat.mul_le_mul_right nxt7 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ e4) (Nat.mul_le_mul_left w2 h3)) h5) h6)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3 = k
    · subst heq; have h1 := h.1; rw [hk3] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hstart : checkE5Loop p6 nxt7 (w2 * 11 ^ e3 * 13 ^ e4) (s2 * powSum 11 e3 * powSum 13 e4) 9 (23 ^ 1) (powSum 23 1) = true := by simpa [pow_one, powSum] using h1
      exact checkE5Loop_sound 9 hp6pos hstart e5 e6 he5 he6 hlim hk5 hk6
    · have hnext : checkE3Loop (13 ^ e4) (powSum 13 e4) p6 nxt7 w2 s2 fuel (11 ^ (k + 1)) (powSum 11 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE3Loop_sound fuel hp6pos hnext e3 e5 e6 (by omega) he5 he6 hlim hk3 hk5 hk6

/- ### Kernel certificates for `g41` (`e4=2, p6=41, nxt7=43`) -/

theorem ok_g41_e2_1 : checkE3Loop 169 183 41 43 21 32 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_2 : checkE3Loop 169 183 41 43 147 228 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_3 : checkE3Loop 169 183 41 43 1029 1600 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_4 : checkE3Loop 169 183 41 43 7203 11204 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_5 : checkE3Loop 169 183 41 43 50421 78432 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_6 : checkE3Loop 169 183 41 43 352947 549028 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_7 : checkE3Loop 169 183 41 43 2470629 3843200 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_8 : checkE3Loop 169 183 41 43 17294403 26902404 11 11 12 = true := by decide +kernel
theorem ok_g41_e2_10 : checkE3Loop 169 183 41 43 847425747 1318217828 11 11 12 = true := by decide +kernel

lemma split_g41_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 12 ≤ e2) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 := by
  have hlt : e2 < 12 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g41 {n w8 s8 e2 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he2_big : ¬ 12 ≤ e2)
    (hp7_lo : 43 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 41 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 41 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 41 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 41 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot41_s8 : ¬ 41 ∣ s8) :
    checkW8 41 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 41 ^ e6 * 43 * 45 * 47 < LIMIT := by
    have h7 : 43 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 45 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 47 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 41 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot41_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
  have hkill5 : hasKillBase 41 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot41_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 41 (powSum 41 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot41_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 41 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot41_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot41_s7 : ¬ 41 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 41 e6 * powSum p7 e7 :=
    fun h => hnot41_s8 (dvd_mul_of_dvd_left h _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 13 ∣ powSum 7 11 := ⟨177452400, by decide⟩
    exact hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 := split_g41_e2 he2 he2_big he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 1 * 7 ^ 1 = 21 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 1 = 32 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 1) (powSum 3 1 * powSum 7 1) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_1
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 2 = 147 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 2 = 228 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 2) (powSum 3 1 * powSum 7 2) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_2
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 3 = 1029 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 3 = 1600 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 3) (powSum 3 1 * powSum 7 3) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_3
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 4 = 7203 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 4 = 11204 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 4) (powSum 3 1 * powSum 7 4) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_4
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 5 = 50421 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 5 = 78432 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 5) (powSum 3 1 * powSum 7 5) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_5
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 6 = 352947 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 6 = 549028 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 6) (powSum 3 1 * powSum 7 6) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_6
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 7 = 2470629 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 7 = 3843200 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 7) (powSum 3 1 * powSum 7 7) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_7
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 8 = 17294403 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 8 = 26902404 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 8) (powSum 3 1 * powSum 7 8) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_8
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 10 = 847425747 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 10 = 1318217828 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 41 43 (3 ^ 1 * 7 ^ 10) (powSum 3 1 * powSum 7 10) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g41_e2_10
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 41) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot41_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g43` (`e4=2, p6=43, nxt7=45`) -/

theorem ok_g43_e2_1 : checkE3Loop 169 183 43 45 21 32 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_2 : checkE3Loop 169 183 43 45 147 228 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_3 : checkE3Loop 169 183 43 45 1029 1600 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_4 : checkE3Loop 169 183 43 45 7203 11204 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_6 : checkE3Loop 169 183 43 45 352947 549028 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_7 : checkE3Loop 169 183 43 45 2470629 3843200 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_8 : checkE3Loop 169 183 43 45 17294403 26902404 11 11 12 = true := by decide +kernel
theorem ok_g43_e2_10 : checkE3Loop 169 183 43 45 847425747 1318217828 11 11 12 = true := by decide +kernel

lemma split_g43_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 11 ≤ e2) (h5 : e2 ≠ 5) (h9 : e2 ≠ 9) :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 := by
  have hlt : e2 < 11 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h5 | exact absurd rfl h9 | decide

lemma check_all_g43 {n w8 s8 e2 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he2_big : ¬ 11 ≤ e2)
    (hp7_lo : 45 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 43 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 43 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 43 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 43 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot43_s8 : ¬ 43 ∣ s8) :
    checkW8 43 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 43 ^ e6 * 45 * 47 * 49 < LIMIT := by
    have h7 : 45 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 47 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 49 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 43 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot43_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
  have hkill5 : hasKillBase 43 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot43_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 43 (powSum 43 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot43_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 43 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot43_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot43_s7 : ¬ 43 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 43 e6 * powSum p7 e7 :=
    fun h => hnot43_s8 (dvd_mul_of_dvd_left h _)
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 43 ∣ powSum 7 5 := ⟨456, by decide⟩
    exact hnot43_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 := split_g43_e2 he2 he2_big he2_ne5 he2_ne9
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 1 * 7 ^ 1 = 21 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 1 = 32 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 1) (powSum 3 1 * powSum 7 1) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_1
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 2 = 147 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 2 = 228 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 2) (powSum 3 1 * powSum 7 2) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_2
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 3 = 1029 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 3 = 1600 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 3) (powSum 3 1 * powSum 7 3) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_3
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 4 = 7203 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 4 = 11204 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 4) (powSum 3 1 * powSum 7 4) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_4
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 6 = 352947 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 6 = 549028 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 6) (powSum 3 1 * powSum 7 6) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_6
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 7 = 2470629 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 7 = 3843200 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 7) (powSum 3 1 * powSum 7 7) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_7
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 8 = 17294403 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 8 = 26902404 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 8) (powSum 3 1 * powSum 7 8) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_8
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 10 = 847425747 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 10 = 1318217828 := by decide
    have hp13 : 13 ^ 2 = 169 := by norm_num
    have hs13 : powSum 13 2 = 183 := by decide
    have hok : checkE3Loop (13 ^ 2) (powSum 13 2) 43 45 (3 ^ 1 * 7 ^ 10) (powSum 3 1 * powSum 7 10) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_10
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 43) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot43_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g31_13p4` (`e4=4, p6=31, nxt7=33`) -/

theorem ok_g31_13p4_e2_1 : checkE3Loop 28561 30941 31 33 21 32 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_2 : checkE3Loop 28561 30941 31 33 147 228 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_3 : checkE3Loop 28561 30941 31 33 1029 1600 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_4 : checkE3Loop 28561 30941 31 33 7203 11204 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_5 : checkE3Loop 28561 30941 31 33 50421 78432 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_6 : checkE3Loop 28561 30941 31 33 352947 549028 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_7 : checkE3Loop 28561 30941 31 33 2470629 3843200 11 11 12 = true := by decide +kernel
theorem ok_g31_13p4_e2_8 : checkE3Loop 28561 30941 31 33 17294403 26902404 11 11 12 = true := by decide +kernel

lemma split_g31_13p4_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 9 ≤ e2)  :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 := by
  have hlt : e2 < 9 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | decide

lemma check_all_g31_13p4 {n w8 s8 e2 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he2_big : ¬ 9 ≤ e2)
    (hp7_lo : 33 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ e5 * 31 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ e5 * 31 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot31_s8 : ¬ 31 ∣ s8) :
    checkW8 31 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ e5 * 31 ^ e6 * 33 * 35 * 37 < LIMIT := by
    have h7 : 33 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 35 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 37 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 31 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot31_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
  have hkill5 : hasKillBase 31 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot31_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 31 (powSum 31 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot31_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 31 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot31_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot31_s7 : ¬ 31 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 e5 * powSum 31 e6 * powSum p7 e7 :=
    fun h => hnot31_s8 (dvd_mul_of_dvd_left h _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 := split_g31_13p4_e2 he2 he2_big 
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 1 * 7 ^ 1 = 21 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 1 = 32 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 1) (powSum 3 1 * powSum 7 1) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_1
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 2 = 147 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 2 = 228 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 2) (powSum 3 1 * powSum 7 2) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_2
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 3 = 1029 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 3 = 1600 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 3) (powSum 3 1 * powSum 7 3) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_3
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 4 = 7203 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 4 = 11204 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 4) (powSum 3 1 * powSum 7 4) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_4
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 5 = 50421 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 5 = 78432 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 5) (powSum 3 1 * powSum 7 5) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_5
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 6 = 352947 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 6 = 549028 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 6) (powSum 3 1 * powSum 7 6) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_6
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 7 = 2470629 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 7 = 3843200 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 7) (powSum 3 1 * powSum 7 7) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_7
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw2 : 3 ^ 1 * 7 ^ 8 = 17294403 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 8 = 26902404 := by decide
    have hp13 : 13 ^ 4 = 28561 := by norm_num
    have hs13 : powSum 13 4 = 30941 := by decide
    have hok : checkE3Loop (13 ^ 4) (powSum 13 4) 31 33 (3 ^ 1 * 7 ^ 8) (powSum 3 1 * powSum 7 8) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using ok_g31_13p4_e2_8
    have hw6_chk := checkE3Loop_sound 11 (by decide : 0 < 31) hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot31_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g53_7f` (`p6=53, 7^1F, 13^2F, nxt7=55`) -/

theorem ok_g53_7f_e3_1 : checkE5Loop 53 55 39039 70272 9 23 24 = true := by decide +kernel
theorem ok_g53_7f_e3_3 : checkE5Loop 53 55 4723719 8573184 9 23 24 = true := by decide +kernel
theorem ok_g53_7f_e3_4 : checkE5Loop 53 55 51960909 94310880 9 23 24 = true := by decide +kernel
theorem ok_g53_7f_e3_6 : checkE5Loop 53 55 6287269989 11411686752 9 23 24 = true := by decide +kernel
theorem ok_g53_7f_e3_7 : checkE5Loop 53 55 69159969879 125528560128 9 23 24 = true := by decide +kernel

lemma split_g53_7f_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma check_all_g53_7f {n w8 s8 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he3_big : ¬ 9 ≤ e3)
    (hp7_lo : 55 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 53 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 53 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 53 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 53 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot53_s8 : ¬ 53 ∣ s8) :
    checkW8 53 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 53 ^ e6 * 55 * 57 * 59 < LIMIT := by
    have h7 : 55 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 59 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill5 : hasKillBase 53 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot53_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 53 (powSum 53 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot53_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 53 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot53_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot53_s7 : ¬ 53 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 53 e6 * powSum p7 e7 :=
    fun h => hnot53_s8 (dvd_mul_of_dvd_left h _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_g53_7f_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  rcases he3_or with rfl | rfl | rfl | rfl | rfl
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 = 39039 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2 = 70272 := by decide
    have hok : checkE5Loop 53 55 (3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g53_7f_e3_1
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 53) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot53_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 = 4723719 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2 = 8573184 := by decide
    have hok : checkE5Loop 53 55 (3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g53_7f_e3_3
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 53) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot53_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 = 51960909 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2 = 94310880 := by decide
    have hok : checkE5Loop 53 55 (3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g53_7f_e3_4
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 53) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot53_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 = 6287269989 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2 = 11411686752 := by decide
    have hok : checkE5Loop 53 55 (3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g53_7f_e3_6
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 53) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot53_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 = 69159969879 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2 = 125528560128 := by decide
    have hok : checkE5Loop 53 55 (3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g53_7f_e3_7
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 53) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot53_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g59_7f` (`p6=59, 7^1F, 13^2F, nxt7=61`) -/

theorem ok_g59_7f_e3_1 : checkE5Loop 59 61 39039 70272 9 23 24 = true := by decide +kernel
theorem ok_g59_7f_e3_3 : checkE5Loop 59 61 4723719 8573184 9 23 24 = true := by decide +kernel
theorem ok_g59_7f_e3_4 : checkE5Loop 59 61 51960909 94310880 9 23 24 = true := by decide +kernel
theorem ok_g59_7f_e3_6 : checkE5Loop 59 61 6287269989 11411686752 9 23 24 = true := by decide +kernel
theorem ok_g59_7f_e3_7 : checkE5Loop 59 61 69159969879 125528560128 9 23 24 = true := by decide +kernel

lemma split_g59_7f_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma check_all_g59_7f {n w8 s8 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he3_big : ¬ 9 ≤ e3)
    (hp7_lo : 61 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 59 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 59 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 59 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 59 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot59_s8 : ¬ 59 ∣ s8) :
    checkW8 59 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 59 ^ e6 * 61 * 63 * 65 < LIMIT := by
    have h7 : 61 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 63 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 65 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill5 : hasKillBase 59 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot59_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 59 (powSum 59 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot59_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 59 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot59_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot59_s7 : ¬ 59 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 59 e6 * powSum p7 e7 :=
    fun h => hnot59_s8 (dvd_mul_of_dvd_left h _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_g59_7f_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  rcases he3_or with rfl | rfl | rfl | rfl | rfl
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 = 39039 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2 = 70272 := by decide
    have hok : checkE5Loop 59 61 (3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g59_7f_e3_1
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 59) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot59_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 = 4723719 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2 = 8573184 := by decide
    have hok : checkE5Loop 59 61 (3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g59_7f_e3_3
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 59) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot59_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 = 51960909 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2 = 94310880 := by decide
    have hok : checkE5Loop 59 61 (3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g59_7f_e3_4
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 59) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot59_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 = 6287269989 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2 = 11411686752 := by decide
    have hok : checkE5Loop 59 61 (3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g59_7f_e3_6
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 59) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot59_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 = 69159969879 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2 = 125528560128 := by decide
    have hok : checkE5Loop 59 61 (3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g59_7f_e3_7
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 59) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot59_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g67_7f` (`p6=67, 7^1F, 13^2F, nxt7=69`) -/

theorem ok_g67_7f_e3_1 : checkE5Loop 67 69 39039 70272 9 23 24 = true := by decide +kernel
theorem ok_g67_7f_e3_3 : checkE5Loop 67 69 4723719 8573184 9 23 24 = true := by decide +kernel
theorem ok_g67_7f_e3_4 : checkE5Loop 67 69 51960909 94310880 9 23 24 = true := by decide +kernel
theorem ok_g67_7f_e3_6 : checkE5Loop 67 69 6287269989 11411686752 9 23 24 = true := by decide +kernel
theorem ok_g67_7f_e3_7 : checkE5Loop 67 69 69159969879 125528560128 9 23 24 = true := by decide +kernel

lemma split_g67_7f_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma check_all_g67_7f {n w8 s8 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he3_big : ¬ 9 ≤ e3)
    (hp7_lo : 69 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 67 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 67 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 67 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 67 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot67_s8 : ¬ 67 ∣ s8) :
    checkW8 67 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 67 ^ e6 * 69 * 71 * 73 < LIMIT := by
    have h7 : 69 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 71 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 73 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill5 : hasKillBase 67 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot67_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 67 (powSum 67 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot67_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 67 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot67_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot67_s7 : ¬ 67 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 67 e6 * powSum p7 e7 :=
    fun h => hnot67_s8 (dvd_mul_of_dvd_left h _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_g67_7f_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  rcases he3_or with rfl | rfl | rfl | rfl | rfl
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 = 39039 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2 = 70272 := by decide
    have hok : checkE5Loop 67 69 (3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g67_7f_e3_1
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 67) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot67_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 = 4723719 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2 = 8573184 := by decide
    have hok : checkE5Loop 67 69 (3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g67_7f_e3_3
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 67) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot67_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 = 51960909 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2 = 94310880 := by decide
    have hok : checkE5Loop 67 69 (3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g67_7f_e3_4
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 67) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot67_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 = 6287269989 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2 = 11411686752 := by decide
    have hok : checkE5Loop 67 69 (3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g67_7f_e3_6
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 67) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot67_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 = 69159969879 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2 = 125528560128 := by decide
    have hok : checkE5Loop 67 69 (3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g67_7f_e3_7
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 67) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot67_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g71_7f` (`p6=71, 7^1F, 13^2F, nxt7=73`) -/

theorem ok_g71_7f_e3_1 : checkE5Loop 71 73 39039 70272 9 23 24 = true := by decide +kernel
theorem ok_g71_7f_e3_3 : checkE5Loop 71 73 4723719 8573184 9 23 24 = true := by decide +kernel
theorem ok_g71_7f_e3_4 : checkE5Loop 71 73 51960909 94310880 9 23 24 = true := by decide +kernel
theorem ok_g71_7f_e3_6 : checkE5Loop 71 73 6287269989 11411686752 9 23 24 = true := by decide +kernel
theorem ok_g71_7f_e3_7 : checkE5Loop 71 73 69159969879 125528560128 9 23 24 = true := by decide +kernel

lemma split_g71_7f_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma check_all_g71_7f {n w8 s8 e3 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he3_big : ¬ 9 ≤ e3)
    (hp7_lo : 73 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 71 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 71 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 71 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 71 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnot71_s8 : ¬ 71 ∣ s8) :
    checkW8 71 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * 71 ^ e6 * 73 * 75 * 77 < LIMIT := by
    have h7 : 73 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 75 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 77 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill5 : hasKillBase 71 (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot71_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase 71 (powSum 71 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot71_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase 71 (powSum p8 e8) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot71_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnot71_s7 : ¬ 71 ∣ powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 * powSum 71 e6 * powSum p7 e7 :=
    fun h => hnot71_s8 (dvd_mul_of_dvd_left h _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by decide⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_g71_7f_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  rcases he3_or with rfl | rfl | rfl | rfl | rfl
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 = 39039 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2 = 70272 := by decide
    have hok : checkE5Loop 71 73 (3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 1 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g71_7f_e3_1
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 71) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot71_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 = 4723719 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2 = 8573184 := by decide
    have hok : checkE5Loop 71 73 (3 ^ 1 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 3 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g71_7f_e3_3
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 71) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot71_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 = 51960909 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2 = 94310880 := by decide
    have hok : checkE5Loop 71 73 (3 ^ 1 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 4 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g71_7f_e3_4
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 71) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot71_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 = 6287269989 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2 = 11411686752 := by decide
    have hok : checkE5Loop 71 73 (3 ^ 1 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 6 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g71_7f_e3_6
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 71) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot71_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hw4 : 3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 = 69159969879 := by norm_num
    have hs4 : powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2 = 125528560128 := by decide
    have hok : checkE5Loop 71 73 (3 ^ 1 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2) (powSum 3 1 * powSum 7 1 * powSum 11 7 * powSum 13 2) 9 (23 ^ 1) (powSum 23 1) = true := by
      rw [hw4, hs4]; simpa [pow_one, powSum] using ok_g71_7f_e3_7
    have hw6_chk := checkE5Loop_sound 9 (by decide : 0 < 71) hok e5 e6 he5 he6 hlim2 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnot71_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g_e4_6` (`e4=6, p6 ∈ [31..127]`) -/

theorem ok_e4_6_e2_1 : checkP6List 4826809 5229043 21 32 8 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_6_e2_2 : checkP6List 4826809 5229043 147 228 57 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_6_e2_3 : checkP6List 4826809 5229043 1029 1600 400 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_6_e2_4 : checkP6List 4826809 5229043 7203 11204 2801 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_6_e2_5 : checkP6List 4826809 5229043 50421 78432 19608 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_6_e2_6 : checkP6List 4826809 5229043 352947 549028 137257 PRIMES_E4HI = true := by decide +kernel

lemma split_e4_6_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 7 ≤ e2)  :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 := by
  have hlt : e2 < 7 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | decide

lemma check_all_e4_6 {n w8 s8 e2 e3 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp6_mem : p6 ∈ PRIMES_E4HI) (hp6_31 : 31 ≤ p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he2_big : ¬ 7 ≤ e2)
    (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 6 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 6 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 6 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 6 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnotp6_s8 : ¬ p6 ∣ s8) :
    checkW8 p6 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 6 * 23 ^ e5 * p6 ^ e6 * (p6 + 2) * (p6 + 2 + 2) * (p6 + 2 + 4) < LIMIT := by
    have h7 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : p6 + 2 + 2 ≤ p8 ^ e8 := le_trans (by linarith only [hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : p6 + 2 + 4 ≤ p9 ^ e9 := le_trans (by linarith only [hp67, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase p6 (powSum 11 e3) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
  have hkill5 : hasKillBase p6 (powSum 23 e5) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase p6 (powSum p6 e6) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase p6 (powSum p8 e8) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnotp6_s7 : ¬ p6 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 6 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnotp6_s8 (dvd_mul_of_dvd_left h _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 := split_e4_6_e2 he2 he2_big 
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_1 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 1) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 1 = 8 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 1 = 21 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 1 = 32 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 1) (powSum 3 1 * powSum 7 1) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_2 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 2) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 2 = 57 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 2 = 147 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 2 = 228 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 2) (powSum 3 1 * powSum 7 2) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_3 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 3) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 3 = 400 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 3 = 1029 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 3 = 1600 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 3) (powSum 3 1 * powSum 7 3) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_4 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 4) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 4 = 2801 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 4 = 7203 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 4 = 11204 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 4) (powSum 3 1 * powSum 7 4) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_5 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 5) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 5 = 19608 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 5 = 50421 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 5 = 78432 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 5) (powSum 3 1 * powSum 7 5) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_6_e2_6 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 6) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 6 = 137257 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 6 = 352947 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 6 = 549028 := by decide
    have hp13 : 13 ^ 6 = 4826809 := by norm_num
    have hs13 : powSum 13 6 = 5229043 := by decide
    have hok : checkE3Loop (13 ^ 6) (powSum 13 6) p6 (p6 + 2) (3 ^ 1 * 7 ^ 6) (powSum 3 1 * powSum 7 6) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ### Kernel certificates for `g_e4_8` (`e4=8, p6 ∈ [31..127]`) -/

theorem ok_e4_8_e2_1 : checkP6List 815730721 883708281 21 32 8 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_8_e2_2 : checkP6List 815730721 883708281 147 228 57 PRIMES_E4HI = true := by decide +kernel
theorem ok_e4_8_e2_3 : checkP6List 815730721 883708281 1029 1600 400 PRIMES_E4HI = true := by decide +kernel

lemma split_e4_8_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 4 ≤ e2)  :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 := by
  have hlt : e2 < 4 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | decide

lemma check_all_e4_8 {n w8 s8 e2 e3 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp6_mem : p6 ∈ PRIMES_E4HI) (hp6_31 : 31 ≤ p6)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he2_big : ¬ 4 ≤ e2)
    (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 8 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 8 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 8 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 <
      2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 8 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot23_s8 : ¬ 23 ∣ s8) (hnotp6_s8 : ¬ p6 ∣ s8) :
    checkW8 p6 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have hlim2 : 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ 8 * 23 ^ e5 * p6 ^ e6 * (p6 + 2) * (p6 + 2 + 2) * (p6 + 2 + 4) < LIMIT := by
    have h7 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : p6 + 2 + 2 ≤ p8 ^ e8 := le_trans (by linarith only [hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : p6 + 2 + 4 ≤ p9 ^ e9 := le_trans (by linarith only [hp67, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase p6 (powSum 11 e3) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _))
  have hkill5 : hasKillBase p6 (powSum 23 e5) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill6 : hasKillBase p6 (powSum p6 e6) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill8 : hasKillBase p6 (powSum p8 e8) = false :=
    hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot13_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s8 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_right (h0) _))
  have hnot7_s7 : ¬ 7 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot7_s8 (dvd_mul_of_dvd_left h _)
  have hnot11_s7 : ¬ 11 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot11_s8 (dvd_mul_of_dvd_left h _)
  have hnot13_s7 : ¬ 13 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot13_s8 (dvd_mul_of_dvd_left h _)
  have hnot23_s7 : ¬ 23 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnot23_s8 (dvd_mul_of_dvd_left h _)
  have hnotp6_s7 : ¬ p6 ∣ powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 8 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
    fun h => hnotp6_s8 (dvd_mul_of_dvd_left h _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 := split_e4_8_e2 he2 he2_big 
  rcases he2_or with rfl | rfl | rfl
  · have hmem_chk := List.all_eq_true.mp ok_e4_8_e2_1 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 1) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 1 = 8 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 1 = 21 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 1 = 32 := by decide
    have hp13 : 13 ^ 8 = 815730721 := by norm_num
    have hs13 : powSum 13 8 = 883708281 := by decide
    have hok : checkE3Loop (13 ^ 8) (powSum 13 8) p6 (p6 + 2) (3 ^ 1 * 7 ^ 1) (powSum 3 1 * powSum 7 1) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_8_e2_2 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 2) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 2 = 57 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 2 = 147 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 2 = 228 := by decide
    have hp13 : 13 ^ 8 = 815730721 := by norm_num
    have hs13 : powSum 13 8 = 883708281 := by decide
    have hok : checkE3Loop (13 ^ 8) (powSum 13 8) p6 (p6 + 2) (3 ^ 1 * 7 ^ 2) (powSum 3 1 * powSum 7 2) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7
  · have hmem_chk := List.all_eq_true.mp ok_e4_8_e2_3 p6 hp6_mem
    have hkill2 : hasKillBase p6 (powSum 7 3) = false :=
      hasKillBase_false (fun h0 => hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot11_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot13_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
        (fun h0 => hnotp6_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _) _) _))
    have hps7 : powSum 7 3 = 400 := by decide
    rw [← hps7, hkill2, Bool.false_or] at hmem_chk
    have hw2 : 3 ^ 1 * 7 ^ 3 = 1029 := by norm_num
    have hs2 : powSum 3 1 * powSum 7 3 = 1600 := by decide
    have hp13 : 13 ^ 8 = 815730721 := by norm_num
    have hs13 : powSum 13 8 = 883708281 := by decide
    have hok : checkE3Loop (13 ^ 8) (powSum 13 8) p6 (p6 + 2) (3 ^ 1 * 7 ^ 3) (powSum 3 1 * powSum 7 3) 11 (11 ^ 1) (powSum 11 1) = true := by
      rw [hp13, hs13, hw2, hs2]; simpa [pow_one, powSum] using hmem_chk
    have hw6_chk := checkE3Loop_sound 11 hp6.pos hok e3 e5 e6 he3 he5 he6 hlim2 hkill3 hkill5 hkill6
    have hchk7 := get_checkW7_of_w6 hp7 hp8 hp9 (by omega) hp67 hp78 hp89 he7 he8 he9 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot23_s7 hnotp6_s7 hw6_chk
    exact checkW7_sound hp8 hp9 (by omega) hp78 hp89 he8 he9 hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hkill8 hchk7

/- ## Section 5: Odd-`e4` elimination, deficiency bounds, mod-4 parity, and `CovBad` lifting to `w8` -/

lemma powSum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) : ∀ e, powSum p e * (p - 1) + 1 = p ^ (e + 1)
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    have ih := powSum_mul_pred_add_one hp e
    have hp1 : (p - 1) + 1 = p := by omega
    calc powSum p (e + 1) * (p - 1) + 1
        = powSum p e * (p - 1) * p + ((p - 1) + 1) := by simp [powSum]; ring
      _ = powSum p e * (p - 1) * p + p := by rw [hp1]
      _ = (powSum p e * (p - 1) + 1) * p := by ring
      _ = p ^ (e + 1) * p := by rw [ih]
      _ = p ^ (e + 2) := by ring

lemma powSum_mul_pred_lt_of_le {a p e : ℕ} (ha : 1 < a) (hap : a ≤ p) :
    powSum p e * (a - 1) < a * p ^ e := by
  have h1 : powSum p e * (p - 1) < p * p ^ e := by
    have := powSum_mul_pred_add_one (by omega : 1 ≤ p) e
    rw [pow_succ'] at this; omega
  have h2 : p * (a - 1) ≤ a * (p - 1) := by
    have h1' : p * (a - 1) + p = p * a := by
      calc p * (a - 1) + p = p * ((a - 1) + 1) := by ring
        _ = p * a := by rw [Nat.sub_add_cancel (by omega)]
    have h2' : a * (p - 1) + a = a * p := by
      calc a * (p - 1) + a = a * ((p - 1) + 1) := by ring
        _ = a * p := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith only [h1', h2', hap]
  have h3 : a * (powSum p e * (p - 1)) < a * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : powSum p e * (p * (a - 1)) ≤ powSum p e * (a * (p - 1)) := Nat.mul_le_mul_left _ h2
  have h5 : p * (powSum p e * (a - 1)) < p * (a * p ^ e) := by
    linarith only [h3, h4,
      show p * (powSum p e * (a - 1)) = powSum p e * (p * (a - 1)) by ring,
      show a * (powSum p e * (p - 1)) = powSum p e * (a * (p - 1)) by ring,
      show a * (p * p ^ e) = p * (a * p ^ e) by ring]
  exact Nat.lt_of_mul_lt_mul_left h5

lemma mul_lt_mul_nat {a b c d : ℕ} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right c (le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt (Nat.zero_le a) h1))

lemma seven_dvd_powSum_13_of_odd {e : ℕ} (he : Odd e) : 7 ∣ powSum 13 e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => exact ⟨2, by decide⟩
  | succ k ih =>
    rcases ih with ⟨a, ha⟩
    have hstep : powSum 13 (2 * (k + 1) + 1) = powSum 13 (2 * k + 1) * 169 + 14 := by
      conv_lhs => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, powSum, powSum]
      ring
    exact ⟨a * 169 + 2, by rw [hstep, ha]; ring⟩

lemma d8_mul_p9_lt {w8 s8 p9 e9 : ℕ} (hp9 : 1 < p9) (hdef : s8 < 2 * w8)
    (hab : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9) :
    (2 * w8 - s8) * p9 < 2 * w8 := by
  have h1 : 2 * w8 * (p9 - 1) < s8 * p9 := ab_tail1 hp9 hp9 le_rfl hab
  have h6 : 2 * w8 * (p9 - 1) + 2 * w8 = 2 * w8 * p9 := by
    have : (p9 - 1) + 1 = p9 := by omega
    calc 2 * w8 * (p9 - 1) + 2 * w8 = 2 * w8 * ((p9 - 1) + 1) := by ring
      _ = 2 * w8 * p9 := by rw [this]
  have h7 : (2 * w8 - s8) * p9 + s8 * p9 = 2 * w8 * p9 := by
    have : (2 * w8 - s8) + s8 = 2 * w8 := by omega
    calc (2 * w8 - s8) * p9 + s8 * p9 = ((2 * w8 - s8) + s8) * p9 := by ring
      _ = 2 * w8 * p9 := by rw [this]
  omega

lemma lt_div_of_mul_req {w d p : ℕ} (hd : 10 ≤ d) (hlt : d * p < 2 * w) : 5 * p < w := by
  have h1 : 10 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

lemma diff_mod4_eq2 {w s : ℕ} (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w) : (2 * w - s) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma excess_mod4_eq2 {n sn : ℕ} (hodd : Odd n) (h4 : 4 ∣ sn) (hab : 2 * n < sn) : (sn - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma not_dvd_of_d8_mod4 {q w s : ℕ} (hq : 7 ≤ q) (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w)
    (hlt : ¬ 10 ≤ 2 * w - s) (hqw : q ∣ w) : ¬ q ∣ s := by
  intro hqs
  have hqd : q ∣ 2 * w - s := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
  have hmod : (2 * w - s) % 4 = 2 := diff_mod4_eq2 hodd h4 hdef
  have hd_or : 2 * w - s = 2 ∨ 2 * w - s = 6 := by omega
  rcases hd_or with h | h <;> (rw [h] at hqd; have := Nat.le_of_dvd (by decide) hqd; omega)

lemma not_dvd_of_E_2_6 {q n sn : ℕ} (hq : 7 ≤ q) (hqn : q ∣ n)
    (hE : sn - 2 * n = 2 ∨ sn - 2 * n = 6) : ¬ q ∣ sn := by
  intro hqs
  have hqE : q ∣ sn - 2 * n := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
  rcases hE with h | h <;> (rw [h] at hqE; have := Nat.le_of_dvd (by decide) hqE; omega)

lemma coprime_w5_gt23 {q : ℕ} (e2 e3 e4 e5 : ℕ) (hq : q.Prime) (hq23 : 23 < q) :
    Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt (by decide) hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq23)

lemma coprime_w6_gtp6 {p6 q : ℕ} (e2 e3 e4 e5 e6 : ℕ) (hp6 : p6.Prime) (hp56 : 23 < p6) (hq : q.Prime) (hqp6 : p6 < q) :
    Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6) q :=
  Nat.Coprime.mul_left (coprime_w5_gt23 e2 e3 e4 e5 hq (by omega))
    (coprime_pow_prime_of_lt hp6 hq hqp6)

lemma not_abundant_general {n e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 a6 a7 a8 a9 : ℕ}
    (ha6 : 1 < a6) (ha7 : 1 < a7) (ha8 : 1 < a8) (ha9 : 1 < a9)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp56 : 23 < p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (h6 : a6 ≤ p6) (h7 : a7 ≤ p7) (h8 : a8 ≤ p8) (h9 : a9 ≤ p9)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hab_n : n.Abundant)
    (hineq : 4 * 7 * 11 * 13 * 23 * a6 * a7 * a8 * a9 ≤
      2 * 3 * 6 * 10 * 12 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) : False := by
  have hc1 : Nat.Coprime (3 ^ 1) (7 ^ e2) := (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)).pow_right e2
  have hc2 : Nat.Coprime (3 ^ 1 * 7 ^ e2) (11 ^ e3) :=
    (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
  have hc3 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3) (13 ^ e4) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
  have hc4 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) (23 ^ e5) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
  have hcop56 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5) (p6 ^ e6) :=
    (coprime_w5_gt23 e2 e3 e4 e5 hp6 hp56).pow_right e6
  have hcop67 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
    (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp7 (by linarith only [hp67])).pow_right e7
  have hcop78 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
    (Nat.Coprime.mul_left (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp8 (by linarith only [hp67, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))).pow_right e8
  have hcop89 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp9 (by linarith only [hp67, hp78, hp89]))
      (coprime_pow_prime_of_lt hp7 hp9 (by linarith only [hp78, hp89])))
      (coprime_pow_prime_of_lt hp8 hp9 (by linarith only [hp89]))).pow_right e9
  have hsig : sigma 1 n = powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rw [hn_eq, sigma_mul_coprime hcop89, sigma_mul_coprime hcop78, sigma_mul_coprime hcop67,
      sigma_mul_coprime hcop56, sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    rw [← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma (by decide : Nat.Prime 13),
      ← powSum_eq_sigma (by decide : Nat.Prime 23), ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7,
      ← powSum_eq_sigma hp8, ← powSum_eq_sigma hp9]
  have hab : 2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig, hn_eq] at h2n
  have f2 := powSum_mul_pred_lt_of_le (by decide : 1 < 7) (le_refl 7) (e := e2)
  have f3 := powSum_mul_pred_lt_of_le (by decide : 1 < 11) (le_refl 11) (e := e3)
  have f4 := powSum_mul_pred_lt_of_le (by decide : 1 < 13) (le_refl 13) (e := e4)
  have f5 := powSum_mul_pred_lt_of_le (by decide : 1 < 23) (le_refl 23) (e := e5)
  have f6 := powSum_mul_pred_lt_of_le ha6 h6 (e := e6)
  have f7 := powSum_mul_pred_lt_of_le ha7 h7 (e := e7)
  have f8 := powSum_mul_pred_lt_of_le ha8 h8 (e := e8)
  have f9 := powSum_mul_pred_lt_of_le ha9 h9 (e := e9)
  have hall := mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat f2 f3) f4) f5) f6) f7) f8) f9
  have hall' := Nat.mul_lt_mul_of_pos_left hall (by decide : 0 < 4)
  have hpos_d : 0 < 6 * 10 * 12 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1) := by
    have : 0 < a6 - 1 := by omega
    have : 0 < a7 - 1 := by omega
    have : 0 < a8 - 1 := by omega
    have : 0 < a9 - 1 := by omega
    positivity
  have hhab := Nat.mul_lt_mul_of_pos_right hab hpos_d
  have hps3 : powSum 3 1 = 4 := by decide
  have hL : 2 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
      (6 * 10 * 12 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) =
      (2 * 3 * 6 * 10 * 12 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) *
      (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
  have hM : powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 *
      (6 * 10 * 12 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) =
      4 * ((powSum 7 e2 * 6) * (powSum 11 e3 * 10) * (powSum 13 e4 * 12) * (powSum 23 e5 * 22) *
      (powSum p6 e6 * (a6 - 1)) * (powSum p7 e7 * (a7 - 1)) * (powSum p8 e8 * (a8 - 1)) * (powSum p9 e9 * (a9 - 1))) := by
    rw [hps3]; ring
  have hR : 4 * ((7 * 7 ^ e2) * (11 * 11 ^ e3) * (13 * 13 ^ e4) * (23 * 23 ^ e5) *
      (a6 * p6 ^ e6) * (a7 * p7 ^ e7) * (a8 * p8 ^ e8) * (a9 * p9 ^ e9)) =
      (4 * 7 * 11 * 13 * 23 * a6 * a7 * a8 * a9) *
      (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
  have hcmp := Nat.mul_le_mul_right (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) hineq
  linarith only [hhab, hall', hL, hM, hR, hcmp]

lemma not_abundant_7f_bounds {n e3 e5 p6 e6 p7 e7 p8 e8 p9 e9 a6 a7 a8 a9 : ℕ}
    (ha6 : 1 < a6) (ha7 : 1 < a7) (ha8 : 1 < a8) (ha9 : 1 < a9)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp56 : 23 < p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (h6 : a6 ≤ p6) (h7 : a7 ≤ p7) (h8 : a8 ≤ p8) (h9 : a9 ≤ p9)
    (hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hab_n : n.Abundant)
    (hineq : 4 * 8 * 11 * 183 * 23 * a6 * a7 * a8 * a9 ≤
      2 * 3 * 7 * 10 * 169 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) : False := by
  have hc1 : Nat.Coprime (3 ^ 1) (7 ^ 1) := by decide
  have hc2 : Nat.Coprime (3 ^ 1 * 7 ^ 1) (11 ^ e3) :=
    (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
  have hc3 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3) (13 ^ 2) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 2
  have hc4 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2) (23 ^ e5) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
  have hcop56 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5) (p6 ^ e6) :=
    (coprime_w5_gt23 1 e3 2 e5 hp6 hp56).pow_right e6
  have hcop67 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
    (coprime_w6_gtp6 1 e3 2 e5 e6 hp6 hp56 hp7 (by linarith only [hp67])).pow_right e7
  have hcop78 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
    (Nat.Coprime.mul_left (coprime_w6_gtp6 1 e3 2 e5 e6 hp6 hp56 hp8 (by linarith only [hp67, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))).pow_right e8
  have hcop89 : Nat.Coprime (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_w6_gtp6 1 e3 2 e5 e6 hp6 hp56 hp9 (by linarith only [hp67, hp78, hp89]))
      (coprime_pow_prime_of_lt hp7 hp9 (by linarith only [hp78, hp89])))
      (coprime_pow_prime_of_lt hp8 hp9 (by linarith only [hp89]))).pow_right e9
  have hsig : sigma 1 n = powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rw [hn_eq, sigma_mul_coprime hcop89, sigma_mul_coprime hcop78, sigma_mul_coprime hcop67,
      sigma_mul_coprime hcop56, sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    rw [← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma (by decide : Nat.Prime 13),
      ← powSum_eq_sigma (by decide : Nat.Prime 23), ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7,
      ← powSum_eq_sigma hp8, ← powSum_eq_sigma hp9]
  have hab : 2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig, hn_eq] at h2n
  have f3 := powSum_mul_pred_lt_of_le (by decide : 1 < 11) (le_refl 11) (e := e3)
  have f5 := powSum_mul_pred_lt_of_le (by decide : 1 < 23) (le_refl 23) (e := e5)
  have f6 := powSum_mul_pred_lt_of_le ha6 h6 (e := e6)
  have f7 := powSum_mul_pred_lt_of_le ha7 h7 (e := e7)
  have f8 := powSum_mul_pred_lt_of_le ha8 h8 (e := e8)
  have f9 := powSum_mul_pred_lt_of_le ha9 h9 (e := e9)
  have hall := mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat f3 f5) f6) f7) f8) f9
  have hall' := Nat.mul_lt_mul_of_pos_left hall (by decide : 0 < 4 * 8 * 183)
  have hpos_d : 0 < 10 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1) := by
    have : 0 < a6 - 1 := by omega
    have : 0 < a7 - 1 := by omega
    have : 0 < a8 - 1 := by omega
    have : 0 < a9 - 1 := by omega
    positivity
  have hhab := Nat.mul_lt_mul_of_pos_right hab hpos_d
  have hps3 : powSum 3 1 = 4 := by decide
  have hps7 : powSum 7 1 = 8 := by decide
  have hps13 : powSum 13 2 = 183 := by decide
  have hL : 2 * (3 ^ 1 * 7 ^ 1 * 11 ^ e3 * 13 ^ 2 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
      (10 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) =
      (2 * 3 * 7 * 10 * 169 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) *
      (11 ^ e3 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
  have hM : powSum 3 1 * powSum 7 1 * powSum 11 e3 * powSum 13 2 * powSum 23 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 *
      (10 * 22 * (a6 - 1) * (a7 - 1) * (a8 - 1) * (a9 - 1)) =
      4 * 8 * 183 * ((powSum 11 e3 * 10) * (powSum 23 e5 * 22) *
      (powSum p6 e6 * (a6 - 1)) * (powSum p7 e7 * (a7 - 1)) * (powSum p8 e8 * (a8 - 1)) * (powSum p9 e9 * (a9 - 1))) := by
    rw [hps3, hps7, hps13]; ring
  have hR : 4 * 8 * 183 * ((11 * 11 ^ e3) * (23 * 23 ^ e5) *
      (a6 * p6 ^ e6) * (a7 * p7 ^ e7) * (a8 * p8 ^ e8) * (a9 * p9 ^ e9)) =
      (4 * 8 * 11 * 183 * 23 * a6 * a7 * a8 * a9) *
      (11 ^ e3 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
  have hcmp := Nat.mul_le_mul_right (11 ^ e3 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) hineq
  linarith only [hhab, hall', hL, hM, hR, hcmp]

lemma covBad_of_w8 {n e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp6 : p6.Prime) (hp56 : 23 < p6) (hp6_lo : 31 ≤ p6) (hp6_hi : p6 ≤ 130)
    (hsize : n < LIMIT) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 33 ≤ p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :
    ∃ U8, CovBad BADBASE (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) U8 ∧
      86 * (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) ≤ 100 * U8 := by
  have hcov5 := covBad_lift_base e2 e3 e4 e5 he2 he3 he4 he5
  set w5 := 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5
  set U5 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * 59945
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
    (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hU5_ge : 59945 ≤ U5 :=
    Nat.le_mul_of_pos_left 59945 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos (by decide) _))
  have hrat5 : 86 * w5 ≤ 100 * U5 := by
    have hbase : 86 * 69069 ≤ 100 * 59945 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * 69069 = w5 := by
      have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
      have h11p : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
      have h13p : 13 ^ 1 * 13 ^ (e4 - 1) = 13 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
      have h23p : 23 ^ 1 * 23 ^ (e5 - 1) = 23 ^ e5 := by rw [← pow_add, Nat.add_sub_cancel' he5]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * 69069
          = 3 ^ 1 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * (13 ^ 1 * 13 ^ (e4 - 1)) * (23 ^ 1 * 23 ^ (e5 - 1)) := by ring
        _ = w5 := by dsimp only [w5]; rw [h7p, h11p, h13p, h23p]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * (86 * 69069) = 86 * w5 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 23 ^ (e5 - 1) * (100 * 59945) = 100 * U5 by dsimp only [U5]; ring]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos
    (coprime_w5_gt23 e2 e3 e4 e5 hp6 hp56) hcov5 bad_le bad_run
    (by linarith only [hp6_hi, hU5_ge] : (2 + 1) * p6 + 9 ≤ U5) e6
  set w6 := w5 * p6 ^ e6
  set U6 := p6 ^ e6 * U5
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hU6_ge : 1858295 ≤ U6 := by
    have h2 : 1858295 = 31 * 59945 := by norm_num
    rw [h2]; exact Nat.mul_le_mul (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)) hU5_ge
  have hrat6 : 86 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (86 * w5) = 86 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 2141139 ≤ w6 := by
    have h1 : 3 ^ 1 * 7 * 11 * 13 * 23 * 31 ≤ w6 := by
      dsimp only [w6, w5]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        le_rfl
        (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
        (Nat.le_self_pow (Nat.ne_of_gt he4) 13))
        (Nat.le_self_pow (Nat.ne_of_gt he5) 23))
        (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 2141139 = 3 ^ 1 * 7 * 11 * 13 * 23 * 31 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 77588 := by
    by_contra hge
    have hge' : 77588 ≤ p7 := not_lt.mp hge
    have h1 : 77588 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 77588 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 77588 ≤ p9 ^ e9 := le_trans (by linarith only [hge', hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have h4 : 2141139 * 77588 * 77588 * 77588 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 9 ≤ U6 := by linarith only [hp7_lt, hU6_ge]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp7 (by linarith only [hp67]))
    hcov6 bad_le bad_run hstep7 e7
  set w7 := w6 * p7 ^ e7
  set U7 := p7 ^ e7 * U6
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hw7_ge : 70657587 ≤ w7 := by
    have h2 : 70657587 = 2141139 * 33 := by norm_num
    rw [h2]; exact Nat.mul_le_mul hw6_ge (le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7))
  have hrat7 : 86 * w7 ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (86 * w6) = 86 * w7 by dsimp [w7]; ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  have hp8_lt : p8 < 3762016 := by
    by_contra hge
    have hge' : 3762016 ≤ p8 := not_lt.mp hge
    have h1 : 3762016 ≤ p8 ^ e8 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h2 : 3762016 ≤ p9 ^ e9 := le_trans (by linarith only [hge', hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have h3 : 70657587 * 3762016 * 3762016 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw7_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep8 : (2 + 1) * p8 + 9 ≤ U7 := by linarith only [hp8_lt, hw7_ge, hrat7]
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp8 (by linarith only [hp67, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcov8 := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le bad_run hstep8 e8
  set U8 := p8 ^ e8 * U7
  have hrat8 : 86 * (w7 * p8 ^ e8) ≤ 100 * U8 := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7
    linarith only [h1, show p8 ^ e8 * (86 * w7) = 86 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * U8 by dsimp [U8]; ring]
  exact ⟨U8, hcov8, hrat8⟩

/- ## Section 6: Shared main assembly & connective dispatch for `13_39039_23c` -/

lemma main_factored {n e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp6 : p6.Prime) (hp56 : 23 < p6) (hp6_lo : 31 ≤ p6) (hp6_hi : p6 ≤ 130)
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 33 ≤ p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hcheck :
      let w6 := 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6
      let s6 := powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 * powSum p6 e6
      let w8 := w6 * p7 ^ e7 * p8 ^ e8
      let s8 := s6 * powSum p7 e7 * powSum p8 e8
      s6 < 2 * w6 → s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) → s8 < 2 * w8 →
      2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9 →
      ¬ 7 ∣ s8 → ¬ 11 ∣ s8 → ¬ 13 ∣ s8 → ¬ 23 ∣ s8 → ¬ p6 ∣ s8 →
      checkW8 p6 p8 w8 s8 = true) :
    n.Pseudoperfect := by
  set w6 := 3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5 * p6 ^ e6
  set s6 := powSum 3 1 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 23 e5 * powSum p6 e6
  set w7 := w6 * p7 ^ e7
  set w8 := w7 * p8 ^ e8
  set s7 := s6 * powSum p7 e7
  set s8 := s7 * powSum p8 e8
  have hw6_pos : 0 < w6 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4))
    (pow_pos (by decide) e5)) (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hw8_pos : 0 < w8 := Nat.mul_pos hw7_pos (pow_pos hp8.pos e8)
  have hcop67p : Nat.Coprime w6 p7 := coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp7 (by linarith only [hp67])
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp8 (by linarith only [hp67, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hcop89p : Nat.Coprime w8 p9 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_w6_gtp6 e2 e3 e4 e5 e6 hp6 hp56 hp9 (by linarith only [hp67, hp78, hp89]))
      (coprime_pow_prime_of_lt hp7 hp9 (by linarith only [hp78, hp89])))
      (coprime_pow_prime_of_lt hp8 hp9 (by linarith only [hp89]))
  have hcop89 : Nat.Coprime w8 (p9 ^ e9) := hcop89p.pow_right e9
  have hsig6 : sigma 1 w6 = s6 := by
    have hc1 : Nat.Coprime (3 ^ 1) (7 ^ e2) := (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 ^ 1 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3) (13 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    have hc4 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) (23 ^ e5) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
    have hc5 : Nat.Coprime (3 ^ 1 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 23 ^ e5) (p6 ^ e6) :=
      (coprime_w5_gt23 e2 e3 e4 e5 hp6 hp56).pow_right e6
    dsimp only [w6, s6]
    rw [sigma_mul_coprime hc5, sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    rw [← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma (by decide : Nat.Prime 13),
      ← powSum_eq_sigma (by decide : Nat.Prime 23), ← powSum_eq_sigma hp6]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hsig8 : sigma 1 w8 = s8 := by dsimp only [w8, s8]; rw [sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hsig_n : sigma 1 n = s8 * powSum p9 e9 := by rw [hn_eq, sigma_mul_coprime hcop89, hsig8, powSum_eq_sigma hp9]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one hb))
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]
    exact hdef_of_fac hw6_pos
      (hgt1_mul (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (hgt1_pow hp9.one_lt he9))
      (by rw [hn_eq]; dsimp only [w6]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]
    exact hdef_of_fac hw7_pos (hgt1_mul (hgt1_pow hp8.one_lt he8) (hgt1_pow hp9.one_lt he9))
      (by rw [hn_eq]; dsimp only [w7, w6]; ring)
  have hdef8 : s8 < 2 * w8 := by
    rw [← hsig8]
    exact hdef_of_fac hw8_pos (hgt1_pow hp9.one_lt he9) hn_eq
  have hdef_prev9 : ∀ j, j < e9 → s8 * powSum p9 j < 2 * (w8 * p9 ^ j) := by
    intro j hjlt
    by_cases hj0 : j = 0
    · subst hj0; simpa [powSum] using hdef8
    · have hcopj : Nat.Coprime w8 (p9 ^ j) := hcop89p.pow_right j
      have hsigj : sigma 1 (w8 * p9 ^ j) = s8 * powSum p9 j := by
        rw [sigma_mul_coprime hcopj, hsig8, powSum_eq_sigma hp9]
      rw [← hsigj]
      have hpow_eq : n = (w8 * p9 ^ j) * p9 ^ (e9 - j) := by
        rw [mul_assoc w8, ← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
        exact hn_eq
      exact hdef_of_fac (Nat.mul_pos hw8_pos (pow_pos hp9.pos j)) (hgt1_pow hp9.one_lt (Nat.sub_pos_of_lt hjlt)) hpow_eq
  have hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig_n, hn_eq] at h2n
  have hodd_w8 : Odd w8 := by
    dsimp only [w8, w7, w6]
    exact (((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 7))).mul
      (Odd.pow (by decide : Odd 11))).mul (Odd.pow (by decide : Odd 13))).mul
      (Odd.pow (⟨11, by norm_num⟩ : Odd 23))).mul
      (Odd.pow (hp6.odd_of_ne_two (by intro h0; linarith only [hp6_lo, h0])))).mul
      (Odd.pow (hp7.odd_of_ne_two (by intro h0; linarith only [hp7_lo, h0])))).mul
      (Odd.pow (hp8.odd_of_ne_two (by intro h0; linarith only [hp7_lo, hp78, h0])))
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact hodd_w8.mul (Odd.pow (hp9.odd_of_ne_two (by intro h0; linarith only [hp7_lo, hp78, hp89, h0])))
  have h4_s8 : 4 ∣ s8 := by
    dsimp only [s8, s7, s6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((by decide : 4 ∣ powSum 3 1)) _) _) _) _) _) _) _
  have h7_w8 : 7 ∣ w8 := by
    have hd : 7 ∣ 7 ^ e2 := dvd_pow_self 7 (Nat.ne_of_gt he2)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _
  have h11_w8 : 11 ∣ w8 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h13_w8 : 13 ∣ w8 := by
    have hd : 13 ∣ 13 ^ e4 := dvd_pow_self 13 (Nat.ne_of_gt he4)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h23_w8 : 23 ∣ w8 := by
    have hd : 23 ∣ 23 ^ e5 := dvd_pow_self 23 (Nat.ne_of_gt he5)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have hp6_w8 : p6 ∣ w8 := by
    have hd : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (Nat.ne_of_gt he6)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hd8_ge : 10 ≤ 2 * w8 - s8 := by
    by_contra hlt
    have hchk := hcheck hdef6 hdef7 hdef8 hab_raw
      (not_dvd_of_d8_mod4 (by decide) hodd_w8 h4_s8 hdef8 hlt h7_w8)
      (not_dvd_of_d8_mod4 (by decide) hodd_w8 h4_s8 hdef8 hlt h11_w8)
      (not_dvd_of_d8_mod4 (by decide) hodd_w8 h4_s8 hdef8 hlt h13_w8)
      (not_dvd_of_d8_mod4 (by decide) hodd_w8 h4_s8 hdef8 hlt h23_w8)
      (not_dvd_of_d8_mod4 (by linarith only [hp6_lo]) hodd_w8 h4_s8 hdef8 hlt hp6_w8)
    exact hlt (checkW8_d8_ge hdef8 hchk)
  obtain ⟨U8, hcov8, hrat8⟩ := covBad_of_w8 hp6 hp56 hp6_lo hp6_hi hsize he2 he3 he4 he5 he6 hp7 hp8 hp9 hp7_lo hp67 hp78 hp89 he7 he8 he9 hn_eq
  have hp9_mul : 5 * p9 < w8 := lt_div_of_mul_req hd8_ge (d8_mul_p9_lt hp9.one_lt hdef8 hab_raw)
  have hw8_ge : 2473015545 ≤ w8 := by
    have h1 : 3 ^ 1 * 7 * 11 * 13 * 23 * 31 * 33 * 35 ≤ w8 := by
      dsimp only [w8, w7, w6]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        le_rfl
        (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
        (Nat.le_self_pow (Nat.ne_of_gt he4) 13))
        (Nat.le_self_pow (Nat.ne_of_gt he5) 23))
        (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)))
        (le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)))
        (le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8))
    have h2 : 2473015545 = 3 ^ 1 * 7 * 11 * 13 * 23 * 31 * 33 * 35 := by norm_num
    rw [h2]; exact h1
  have hrat8' : 86 * w8 ≤ 100 * U8 := hrat8
  have hstep9 : (2 + 1) * p9 + 9 ≤ U8 := by linarith only [hp9_mul, hw8_ge, hrat8']
  have hcov_n := covBad_lift_new_prime_pow hp9 hw8_pos hcop89p hcov8 bad_le bad_run hstep9 e9
  rw [← hn_eq] at hcov_n
  set Un := p9 ^ e9 * U8
  have hrat_n : 86 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p9 ^ e9) hrat8'
    rw [hn_eq]
    linarith only [h1, show p9 ^ e9 * (86 * w8) = 86 * (w8 * p9 ^ e9) by ring,
      show p9 ^ e9 * (100 * U8) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp9 (by linarith only [hp7_lo, hp78, hp89]) he9 (by rwa [hsig8]) hcop89
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BADBASE := by
    intro hmem
    have hE_eq : E = s8 * powSum p9 e9 - 2 * (w8 * p9 ^ e9) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s8 _
    have h2n_lt : 2 * n < sigma 1 n := by rw [hsig_n, hn_eq]; exact hab_raw
    have hE_mod4 : E % 4 = 2 := excess_mod4_eq2 hodd_n h4_sn h2n_lt
    have hE_cases : E = 2 ∨ E = 6 := by
      simp only [BADBASE, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · left; exact h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · right; exact h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
    have hE_sn : s8 * powSum p9 e9 - 2 * n = 2 ∨ s8 * powSum p9 e9 - 2 * n = 6 := by
      have h1 : E = s8 * powSum p9 e9 - 2 * n := by dsimp only [E]; rw [hsig_n]
      rwa [← h1]
    have hnot7_sn : ¬ 7 ∣ s8 * powSum p9 e9 := not_dvd_of_E_2_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h7_w8 _) hE_sn
    have hnot11_sn : ¬ 11 ∣ s8 * powSum p9 e9 := not_dvd_of_E_2_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h11_w8 _) hE_sn
    have hnot13_sn : ¬ 13 ∣ s8 * powSum p9 e9 := not_dvd_of_E_2_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h13_w8 _) hE_sn
    have hnot23_sn : ¬ 23 ∣ s8 * powSum p9 e9 := not_dvd_of_E_2_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h23_w8 _) hE_sn
    have hnotp6_sn : ¬ p6 ∣ s8 * powSum p9 e9 := not_dvd_of_E_2_6 (by linarith only [hp6_lo]) (by rw [hn_eq]; exact dvd_mul_of_dvd_left hp6_w8 _) hE_sn
    have hchk := hcheck hdef6 hdef7 hdef8 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot23_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnotp6_sn (dvd_mul_of_dvd_left h _))
    have hs8_hi : 6 < s8 := by
      have h3_ge : 4 = powSum 3 1 := by decide
      have h7_ge : 8 ≤ powSum 7 e2 := by
        have h1 := powSum_pos 7 (e2 - 1)
        have h2 : powSum 7 e2 = powSum 7 (e2 - 1) * 7 + 1 := by
          conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, powSum]
        omega
      have hpos : 1 ≤ powSum 11 e3 * powSum 13 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (powSum_pos 11 e3) (powSum_pos 13 e4)) (powSum_pos 23 e5))
          (powSum_pos p6 e6)) (powSum_pos p7 e7)) (powSum_pos p8 e8)
      have hmul : s8 = (powSum 3 1 * powSum 7 e2) * (powSum 11 e3 * powSum 13 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by
        dsimp only [s8, s7, s6]; ring
      rw [← h3_ge] at hmul
      nlinarith only [h7_ge, hpos, hmul]
    have hkill9 : hasKillBase p6 (powSum p9 e9) = false :=
      hasKillBase_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot13_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot23_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnotp6_sn (dvd_mul_of_dvd_right h0 _))
    rw [hE_eq] at hE_cases
    exact checkW8_elim_sound hp9 (by linarith only [hp89]) (by linarith only [hp7_lo, hp78, hp89]) he9 hs8_hi hdef8
      (hn_eq ▸ hsize) hab_raw hdef_prev9 hkill9 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

lemma prime_mem_e4hi {p : ℕ} (hp : p.Prime) (hlo : 31 ≤ p) (hhi : p ≤ 130) :
    p ∈ PRIMES_E4HI := by
  have hlt : p < 131 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | decide

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨h37, h47, h7sq_53, h13p4_33, h31⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, hx1_p, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, hx2_p, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, hx3_p, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, hx4_p, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, hx5_p, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases hx1_p with ⟨hx1pr, hx1p, hx1_le, hx1f⟩
  rcases hx2_p with ⟨hx2pr, hx2p, hx2_le, hx2f⟩
  rcases hx3_p with ⟨hx3pr, hx3p, hx3_le, hx3f⟩
  rcases hx4_p with ⟨hx4pr, hx4p, hx4_le, hx4f⟩
  rcases hx5_p with ⟨hx5pr, hx5p, hx5_le, hx5f⟩
  have hx1_p := And.intro hx1pr (And.intro hx1p (And.intro hx1_le hx1f))
  have hx2_p := And.intro hx2pr (And.intro hx2p (And.intro hx2_le hx2f))
  have hx3_p := And.intro hx3pr (And.intro hx3p (And.intro hx3_le hx3f))
  have hx4_p := And.intro hx4pr (And.intro hx4p (And.intro hx4_le hx4f))
  have hx5_p := And.intro hx5pr (And.intro hx5p (And.intro hx5_le hx5f))
  dsimp only at hx1p hx2p hx3p hx4p hx5p hx2_le hx3_le hx4_le hx5_le
  have he1 : x1.2 = 1 := (hx1f rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | ⟨⟨p9, e9⟩, _ | _⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, hp6_gt2, hp6, hp6_odd, he6, hp7_lo, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, hp89, hp9_gt2, hp9, hp9_odd, he9, _⟩
    have hys3_fold : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) [(p7, e7), (p8, e8), (p9, e9)] (p6 + 2) :=
      ⟨hp7_lo, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, hp89, hp9_gt2, hp9, hp9_odd, he9, trivial⟩
    have hn_gen : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1]
      ring
    have hp6_hi : p6 ≤ 130 := by
      by_contra hgt
      have h131 : 131 ≤ p6 := Nat.lt_of_not_le hgt
      exact not_abundant_general (by decide : 1 < 131) (by decide : 1 < 133) (by decide : 1 < 135) (by decide : 1 < 137)
        hp6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 h131
        (by linarith only [h131, hp7_lo]) (by linarith only [h131, hp7_lo, hp78]) (by linarith only [h131, hp7_lo, hp78, hp89])
        hn_gen hweird.1 (by norm_num)
    by_cases hodd_e4 : Odd x4.2
    · exact hweird.2 (main_factored hp6 (by omega) hp6_lo hp6_hi hsize hweird.1 hprim hx2_le hx3_le hx4_le hx5_le he6
        hp7 hp8 hp9 (by omega : 33 ≤ p7) hp7_lo hp78 hp89 he7 he8 he9 hn_gen
        (fun _ _ _ _ hnot7 _ _ _ _ =>
          False.elim (hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (seven_dvd_powSum_13_of_odd hodd_e4) _) _) _) _) _))))
    · have he4_ge2 : 2 ≤ x4.2 := by
        rcases Nat.not_odd_iff_even.mp hodd_e4 with ⟨m, hm⟩; omega
      by_cases he4_2 : x4.2 = 2
      · by_cases hge53 : 53 ≤ p6
        · by_cases he2_1 : x2.2 = 1
          · by_cases hge73 : 73 ≤ p6
            · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                rw [hn_gen, he2_1, he4_2]
              by_cases hp6_73 : p6 = 73
              · subst hp6_73
                have hp7_79 : 79 ≤ p7 := by
                  by_contra hlt
                  have : 75 ≤ p7 := by omega
                  have : p7 < 79 := by omega
                  interval_cases p7 <;> exact absurd hp7 (by decide)
                have hp8_83 : 83 ≤ p8 := by
                  by_contra hlt
                  have : 81 ≤ p8 := by omega
                  have : p8 < 83 := by omega
                  interval_cases p8 <;> exact absurd hp8 (by decide)
                have hp9_89 : 89 ≤ p9 := by
                  by_contra hlt
                  have : 85 ≤ p9 := by omega
                  have : p9 < 89 := by omega
                  interval_cases p9 <;> exact absurd hp9 (by decide)
                exact not_abundant_7f_bounds (by decide : 1 < 73) (by decide : 1 < 79) (by decide : 1 < 83) (by decide : 1 < 89)
                  hp6 hp7 hp8 hp9 (by decide) hp7_lo hp78 hp89 le_rfl hp7_79 hp8_83 hp9_89
                  hn_eq hweird.1 (by norm_num)
              · have hp6_79 : 79 ≤ p6 := by
                  by_contra hlt; have : p6 < 79 := by omega
                  interval_cases p6 <;> first | exact absurd rfl hp6_73 | exact absurd hp6 (by decide)
                exact not_abundant_7f_bounds (by decide : 1 < 79) (by decide : 1 < 81) (by decide : 1 < 83) (by decide : 1 < 85)
                  hp6 hp7 hp8 hp9 (by omega) hp7_lo hp78 hp89 hp6_79
                  (by linarith only [hp6_79, hp7_lo]) (by linarith only [hp6_79, hp7_lo, hp78]) (by linarith only [hp6_79, hp7_lo, hp78, hp89])
                  hn_eq hweird.1 (by norm_num)
            · have hp6_lt : p6 < 73 := by omega
              have hp6_or : p6 = 53 ∨ p6 = 59 ∨ p6 = 61 ∨ p6 = 67 ∨ p6 = 71 := by
                interval_cases p6 <;> first | exact absurd hp6 (by decide) | decide
              rcases hp6_or with rfl | rfl | rfl | rfl | rfl
              · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 53 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                  dsimp only [n]
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he2_1, he4_2]
                  ring
                by_cases he3_big : 9 ≤ x3.2
                · exfalso
                  have h3 : 11 ^ 9 ≤ 11 ^ x3.2 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
                  have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                  have h6 : 53 ≤ 53 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 53
                  have h7 : 55 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                  have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                  have h9 : 59 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                  have hbig : 3 ^ 1 * 7 ^ 1 * 11 ^ 9 * 13 ^ 2 * 23 * 53 * 55 * 57 * 59 ≤ n := by
                    rw [hn_eq]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      le_rfl h3) le_rfl) h5) h6) h7) h8) h9
                  exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
                exact hweird.2 (main_factored (p6 := 53) (by decide) (by decide) (by decide) (by decide)
                  hsize hweird.1 hprim (by decide : 1 ≤ 1) hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
                  (by omega : 33 ≤ p7) (by omega : 53 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
                  (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6 =>
                    check_all_g53_7f hsize hp7 hp8 hp9 hx3_le hx5_le he6 he3_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6))
              · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 59 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                  dsimp only [n]
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he2_1, he4_2]
                  ring
                by_cases he3_big : 9 ≤ x3.2
                · exfalso
                  have h3 : 11 ^ 9 ≤ 11 ^ x3.2 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
                  have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                  have h6 : 59 ≤ 59 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 59
                  have h7 : 61 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                  have h8 : 63 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                  have h9 : 65 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                  have hbig : 3 ^ 1 * 7 ^ 1 * 11 ^ 9 * 13 ^ 2 * 23 * 59 * 61 * 63 * 65 ≤ n := by
                    rw [hn_eq]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      le_rfl h3) le_rfl) h5) h6) h7) h8) h9
                  exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
                exact hweird.2 (main_factored (p6 := 59) (by decide) (by decide) (by decide) (by decide)
                  hsize hweird.1 hprim (by decide : 1 ≤ 1) hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
                  (by omega : 33 ≤ p7) (by omega : 59 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
                  (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6 =>
                    check_all_g59_7f hsize hp7 hp8 hp9 hx3_le hx5_le he6 he3_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6))
              · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 61 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                  dsimp only [n]
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he2_1, he4_2]
                  ring
                exact hweird.2 (main_factored (p6 := 61) (by decide) (by decide) (by decide) (by decide)
                  hsize hweird.1 hprim (by decide : 1 ≤ 1) hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
                  (by omega : 33 ≤ p7) (by omega : 61 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
                  (fun _ _ _ _ _ _ _ _ hnot61 =>
                    False.elim (hnot61 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨3, by decide⟩ : 61 ∣ powSum 13 2) _) _) _) _) _))))
              · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 67 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                  dsimp only [n]
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he2_1, he4_2]
                  ring
                by_cases he3_big : 9 ≤ x3.2
                · exfalso
                  have h3 : 11 ^ 9 ≤ 11 ^ x3.2 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
                  have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                  have h6 : 67 ≤ 67 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 67
                  have h7 : 69 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                  have h8 : 71 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                  have h9 : 73 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                  have hbig : 3 ^ 1 * 7 ^ 1 * 11 ^ 9 * 13 ^ 2 * 23 * 67 * 69 * 71 * 73 ≤ n := by
                    rw [hn_eq]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      le_rfl h3) le_rfl) h5) h6) h7) h8) h9
                  exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
                exact hweird.2 (main_factored (p6 := 67) (by decide) (by decide) (by decide) (by decide)
                  hsize hweird.1 hprim (by decide : 1 ≤ 1) hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
                  (by omega : 33 ≤ p7) (by omega : 67 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
                  (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6 =>
                    check_all_g67_7f hsize hp7 hp8 hp9 hx3_le hx5_le he6 he3_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6))
              · have hn_eq : n = 3 ^ 1 * 7 ^ 1 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 71 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                  dsimp only [n]
                  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he2_1, he4_2]
                  ring
                by_cases he3_big : 9 ≤ x3.2
                · exfalso
                  have h3 : 11 ^ 9 ≤ 11 ^ x3.2 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
                  have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                  have h6 : 71 ≤ 71 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 71
                  have h7 : 73 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                  have h8 : 75 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                  have h9 : 77 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                  have hbig : 3 ^ 1 * 7 ^ 1 * 11 ^ 9 * 13 ^ 2 * 23 * 71 * 73 * 75 * 77 ≤ n := by
                    rw [hn_eq]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      le_rfl h3) le_rfl) h5) h6) h7) h8) h9
                  exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
                exact hweird.2 (main_factored (p6 := 71) (by decide) (by decide) (by decide) (by decide)
                  hsize hweird.1 hprim (by decide : 1 ≤ 1) hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
                  (by omega : 33 ≤ p7) (by omega : 71 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
                  (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6 =>
                    check_all_g71_7f hsize hp7 hp8 hp9 hx3_le hx5_le he6 he3_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h6))
          · have he2_2 : 2 ≤ x2.2 := by omega
            have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                [(3, 1, true), (7, 2, false), (11, 1, false), (13, 2, true), (23, 1, false)]
                [x1, x2, x3, x4, x5] :=
              List.Forall₂.cons hx1_p (List.Forall₂.cons ⟨hx2pr, hx2p, he2_2, fun h => by cases h⟩
                (List.Forall₂.cons hx3_p (List.Forall₂.cons ⟨hx4pr, hx4p, he4_ge2, fun _ => he4_2.symm⟩
                  (List.Forall₂.cons hx5_p List.Forall₂.nil))))
            have hys4_53 : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
                cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
                (fun _ : ℕ => True) [(p6, e6), (p7, e7), (p8, e8), (p9, e9)] 53 :=
              ⟨hge53, hp6_gt2, hp6, hp6_odd, he6, hys3_fold⟩
            exact h7sq_53 [x1, x2, x3, x4, x5] [(p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨hxs', hys4_53, rfl⟩ hpc hsize hweird hprim
        · have hp6_lt : p6 < 53 := by omega
          have hp6_or : p6 = 31 ∨ p6 = 37 ∨ p6 = 41 ∨ p6 = 43 ∨ p6 = 47 := by
            interval_cases p6 <;> first | exact absurd hp6 (by decide) | decide
          rcases hp6_or with rfl | rfl | rfl | rfl | rfl
          · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                [(3, 1, true), (7, 1, false), (11, 1, false), (13, 2, true), (23, 1, false), (31, 1, false)]
                [x1, x2, x3, x4, x5, (31, e6)] :=
              List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p
                (List.Forall₂.cons ⟨hx4pr, hx4p, he4_ge2, fun _ => he4_2.symm⟩
                  (List.Forall₂.cons hx5_p (List.Forall₂.cons ⟨hp6, rfl, he6, fun h => by cases h⟩ List.Forall₂.nil)))))
            have happ : [x1, x2, x3, x4, x5, (31, e6)] ++ [(p7, e7), (p8, e8), (p9, e9)] = [x1, x2, x3, x4, x5] ++ ((31, e6) :: [(p7, e7), (p8, e8), (p9, e9)]) := by simp
            exact h31 [x1, x2, x3, x4, x5, (31, e6)] [(p7, e7), (p8, e8), (p9, e9)] ⟨hxs', hys3_fold, rfl⟩
              (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
          · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                [(3, 1, true), (7, 1, false), (11, 1, false), (13, 2, true), (23, 1, false), (37, 1, false)]
                [x1, x2, x3, x4, x5, (37, e6)] :=
              List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p
                (List.Forall₂.cons ⟨hx4pr, hx4p, he4_ge2, fun _ => he4_2.symm⟩
                  (List.Forall₂.cons hx5_p (List.Forall₂.cons ⟨hp6, rfl, he6, fun h => by cases h⟩ List.Forall₂.nil)))))
            have happ : [x1, x2, x3, x4, x5, (37, e6)] ++ [(p7, e7), (p8, e8), (p9, e9)] = [x1, x2, x3, x4, x5] ++ ((37, e6) :: [(p7, e7), (p8, e8), (p9, e9)]) := by simp
            exact h37 [x1, x2, x3, x4, x5, (37, e6)] [(p7, e7), (p8, e8), (p9, e9)] ⟨hxs', hys3_fold, rfl⟩
              (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
          · have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 41 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
              rw [hn_gen, he4_2]
            by_cases he2_big : 12 ≤ x2.2
            · exfalso
              have h2 : 7 ^ 12 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
              have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
              have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
              have h6 : 41 ≤ 41 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 41
              have h7 : 43 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
              have h8 : 45 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
              have h9 : 47 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
              have hbig : 3 ^ 1 * 7 ^ 12 * 11 * 13 ^ 2 * 23 * 41 * 43 * 45 * 47 ≤ n := by
                rw [hn_eq]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul le_rfl h2) h3) le_rfl) h5) h6) h7) h8) h9
              exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
            exact hweird.2 (main_factored (p6 := 41) (by decide) (by decide) (by decide) (by decide)
              hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
              (by omega : 33 ≤ p7) (by omega : 41 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
              (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h41 =>
                check_all_g41 hsize hp7 hp8 hp9 hx2_le hx3_le hx5_le he6 he2_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h41))
          · have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 2 * 23 ^ x5.2 * 43 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
              rw [hn_gen, he4_2]
            by_cases he2_big : 11 ≤ x2.2
            · exfalso
              have h2 : 7 ^ 11 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
              have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
              have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
              have h6 : 43 ≤ 43 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 43
              have h7 : 45 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
              have h8 : 47 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
              have h9 : 49 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
              have hbig : 3 ^ 1 * 7 ^ 11 * 11 * 13 ^ 2 * 23 * 43 * 45 * 47 * 49 ≤ n := by
                rw [hn_eq]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul le_rfl h2) h3) le_rfl) h5) h6) h7) h8) h9
              exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
            exact hweird.2 (main_factored (p6 := 43) (by decide) (by decide) (by decide) (by decide)
              hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 2) hx5_le he6 hp7 hp8 hp9
              (by omega : 33 ≤ p7) (by omega : 43 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
              (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h43 =>
                check_all_g43 hsize hp7 hp8 hp9 hx2_le hx3_le hx5_le he6 he2_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h43))
          · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                [(3, 1, true), (7, 1, false), (11, 1, false), (13, 2, true), (23, 1, false), (47, 1, false)]
                [x1, x2, x3, x4, x5, (47, e6)] :=
              List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p
                (List.Forall₂.cons ⟨hx4pr, hx4p, he4_ge2, fun _ => he4_2.symm⟩
                  (List.Forall₂.cons hx5_p (List.Forall₂.cons ⟨hp6, rfl, he6, fun h => by cases h⟩ List.Forall₂.nil)))))
            have happ : [x1, x2, x3, x4, x5, (47, e6)] ++ [(p7, e7), (p8, e8), (p9, e9)] = [x1, x2, x3, x4, x5] ++ ((47, e6) :: [(p7, e7), (p8, e8), (p9, e9)]) := by simp
            exact h47 [x1, x2, x3, x4, x5, (47, e6)] [(p7, e7), (p8, e8), (p9, e9)] ⟨hxs', hys3_fold, rfl⟩
              (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
      · by_cases he4_4 : x4.2 = 4
        · by_cases hge33 : 33 ≤ p6
          · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                [(3, 1, true), (7, 1, false), (11, 1, false), (13, 4, true), (23, 1, false)]
                [x1, x2, x3, x4, x5] :=
              List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p
                (List.Forall₂.cons ⟨hx4pr, hx4p, by dsimp; omega, fun _ => he4_4.symm⟩
                  (List.Forall₂.cons hx5_p List.Forall₂.nil))))
            have hys4_33 : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
                cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
                (fun _ : ℕ => True) [(p6, e6), (p7, e7), (p8, e8), (p9, e9)] 33 :=
              ⟨hge33, hp6_gt2, hp6, hp6_odd, he6, hys3_fold⟩
            exact h13p4_33 [x1, x2, x3, x4, x5] [(p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨hxs', hys4_33, rfl⟩ hpc hsize hweird hprim
          · have hp6_31_eq : p6 = 31 := by
              have hne32 : p6 ≠ 32 := fun h => absurd (h ▸ hp6) (by decide)
              omega
            subst hp6_31_eq
            have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 4 * 23 ^ x5.2 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
              rw [hn_gen, he4_4]
            by_cases he2_big : 9 ≤ x2.2
            · exfalso
              have h2 : 7 ^ 9 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
              have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
              have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
              have h6 : 31 ≤ 31 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 31
              have h7 : 33 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
              have h8 : 35 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
              have h9 : 37 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
              have hbig : 3 ^ 1 * 7 ^ 9 * 11 * 13 ^ 4 * 23 * 31 * 33 * 35 * 37 ≤ n := by
                rw [hn_eq]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul le_rfl h2) h3) le_rfl) h5) h6) h7) h8) h9
              exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
            exact hweird.2 (main_factored (p6 := 31) (by decide) (by decide) (by decide) (by decide)
              hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 4) hx5_le he6 hp7 hp8 hp9
              hp7_lo (by omega : 31 + 2 ≤ p7) hp78 hp89 he7 he8 he9 hn_eq
              (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h31 =>
                check_all_g31_13p4 hsize hp7 hp8 hp9 hx2_le hx3_le hx5_le he6 he2_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 h31))
        · by_cases he4_big : 12 ≤ x4.2
          · exfalso
            have h2 : 7 ≤ 7 ^ x2.2 := Nat.le_self_pow (Nat.ne_of_gt hx2_le) 7
            have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
            have h4 : 13 ^ 12 ≤ 13 ^ x4.2 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_big
            have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
            have h6 : 31 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
            have h7 : 33 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp7_lo]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
            have h8 : 35 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
            have h9 : 37 ≤ p9 ^ e9 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
            have hbig : 3 ^ 1 * 7 * 11 * 13 ^ 12 * 23 * 31 * 33 * 35 * 37 ≤ n := by
              rw [hn_gen]
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8) h9
            exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
          · have he4_or : x4.2 = 6 ∨ x4.2 = 8 ∨ x4.2 = 10 := by
              rcases Nat.not_odd_iff_even.mp hodd_e4 with ⟨m, hm⟩; omega
            have hp6_mem : p6 ∈ PRIMES_E4HI := prime_mem_e4hi hp6 hp6_lo hp6_hi
            rcases he4_or with he4_6 | he4_8 | he4_10
            · have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 6 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                rw [hn_gen, he4_6]
              by_cases he2_big : 7 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 7 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                have h6 : 31 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 33 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp7_lo]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 35 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have h9 : 37 ≤ p9 ^ e9 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                have hbig : 3 ^ 1 * 7 ^ 7 * 11 * 13 ^ 6 * 23 * 31 * 33 * 35 * 37 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) le_rfl) h5) h6) h7) h8) h9
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored hp6 (by omega) hp6_lo hp6_hi
                hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 6) hx5_le he6 hp7 hp8 hp9
                (by omega : 33 ≤ p7) hp7_lo hp78 hp89 he7 he8 he9 hn_eq
                (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 hp6s =>
                  check_all_e4_6 hsize hp6 hp7 hp8 hp9 hp6_mem hp6_lo hx2_le hx3_le hx5_le he6 he2_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 hp6s))
            · have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 8 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                rw [hn_gen, he4_8]
              by_cases he2_big : 4 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 4 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h5 : 23 ≤ 23 ^ x5.2 := Nat.le_self_pow (Nat.ne_of_gt hx5_le) 23
                have h6 : 31 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 33 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp7_lo]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 35 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have h9 : 37 ≤ p9 ^ e9 := le_trans (by linarith only [hp6_lo, hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
                have hbig : 3 ^ 1 * 7 ^ 4 * 11 * 13 ^ 8 * 23 * 31 * 33 * 35 * 37 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) le_rfl) h5) h6) h7) h8) h9
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored hp6 (by omega) hp6_lo hp6_hi
                hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 8) hx5_le he6 hp7 hp8 hp9
                (by omega : 33 ≤ p7) hp7_lo hp78 hp89 he7 he8 he9 hn_eq
                (fun hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 hp6s =>
                  check_all_e4_8 hsize hp6 hp7 hp8 hp9 hp6_mem hp6_lo hx2_le hx3_le hx5_le he6 he2_big hp7_lo hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw h7 h11 h13 h23 hp6s))
            · have hn_eq : n = 3 ^ 1 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 10 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                rw [hn_gen, he4_10]
              exact hweird.2 (main_factored hp6 (by omega) hp6_lo hp6_hi
                hsize hweird.1 hprim hx2_le hx3_le (by decide : 1 ≤ 10) hx5_le he6 hp7 hp8 hp9
                (by omega : 33 ≤ p7) hp7_lo hp78 hp89 he7 he8 he9 hn_eq
                (fun _ _ _ _ _ _ _ hnot23 _ =>
                  False.elim (hnot23 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨6493334761, by decide⟩ : 23 ∣ powSum 13 10) _) _) _) _) _))))
  · simp at hys_len

end OMA.OddWeirdBox_13_39039_23c

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.OddWeirdBox_13_39039_23c.main
