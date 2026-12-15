import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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

namespace OMA.OddWeirdBox_3_693_19_41c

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

/- ## Section 3: `CovBad` base `13167 = 3^2 * 7 * 11 * 19` (`U = 11786`, `step = 2`) -/

def BADBASE : List ℕ := [2, 5, 6]

lemma ok_props_bad : checkBadProps BADBASE 6 2 = true := by decide
lemma bad_le : ∀ b ∈ BADBASE, b ≤ 6 := (checkBadProps_sound ok_props_bad).1
lemma bad_run : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BADBASE := (checkBadProps_sound ok_props_bad).2

lemma ok_cov_base :
    checkCovBad BADBASE 6 13167 64 [1, 3, 7, 9, 11, 19, 21] [33, 57, 63, 77, 99, 133, 171, 209, 231, 399, 627, 693, 1197, 1463, 1881, 4389] = true := by
  decide +kernel

lemma covBad_base : CovBad BADBASE 13167 11786 := by
  have h := covBad_of_check ok_cov_base
  have hu : 64 + ([33, 57, 63, 77, 99, 133, 171, 209, 231, 399, 627, 693, 1197, 1463, 1881, 4389] : List ℕ).sum = 11786 := by decide
  rwa [hu] at h

lemma ok_mod_7 : checkModCover 13167 7 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_11 : checkModCover 13167 11 20 [1, 3, 7, 9] = true := by decide +kernel
lemma ok_mod_19 : checkModCover 13167 19 52 [1, 3, 7, 9, 11, 21] = true := by decide +kernel

lemma covBad_lift_base (e2 e3 e4 : ℕ) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    CovBad BADBASE (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4)
      (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * 11786) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 13167)
    covBad_base bad_le ok_mod_7 (by decide : 7 * (6 + 1) + 13 ≤ 11786 + 1) (e2 - 1)
  have hm1_pos : 0 < 13167 * 7 ^ (e2 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 11786 ≤ 7 ^ (e2 - 1) * 11786 := Nat.le_mul_of_pos_left 11786 (pow_pos (by decide) _)
  have hp11 := checkModCover_sound ok_mod_11
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 11) hm1_pos h1 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (hp11.1 b hb).1 _, (hp11.1 b hb).2⟩) hp11.2 (by omega) (e3 - 1)
  have hm2_pos : 0 < 13167 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hU2_ge : 11786 ≤ 11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 11786) :=
    le_trans hU1_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hp19 := checkModCover_sound ok_mod_19
  have h3 := covBad_lift_same_prime_pow (by decide : Nat.Prime 19) hm2_pos h2 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp19.1 b hb).1 _) _, (hp19.1 b hb).2⟩)
    hp19.2 (by omega) (e4 - 1)
  have hm : 13167 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 := by
    have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    have h11p : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have h19p : 19 ^ 1 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
    calc 13167 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1)
        = 3 ^ 2 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * (19 ^ 1 * 19 ^ (e4 - 1)) := by ring
      _ = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 := by rw [h7p, h11p, h19p]
  have hU : 19 ^ (e4 - 1) * (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 11786)) =
      7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * 11786 := by ring
  rwa [hm, hU] at h3

/- ## Section 4: Parameterized pure-`ℕ` kernel checker (`rem = 3`, `E ∈ {2, 5, 6}`, zero parity proof!) -/

def hasSmallFactor (p : ℕ) : Bool :=
  Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 || Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 || Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 || Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0

def hasKillBase (p5 s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 19) 0 || Nat.beq (s % p5) 0

def checkE8Pow (p5 w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      hasKillBase p5 s8p ||
        (!Nat.beq (s7 * s8p - 2 * w7 * pe8) 2 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 5 &&
         !Nat.beq (s7 * s8p - 2 * w7 * pe8) 6)
    else
      checkE8Pow p5 w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (p5 w7 s7 p7 d7 E : ℕ) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      hasKillBase p5 (q + 1)

def checkW7 (p5 p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 6 then false
    else
      let ok1 := checkE8One p5 w7 s7 p7 d7 2 && checkE8One p5 w7 s7 p7 d7 5 &&
        checkE8One p5 w7 s7 p7 d7 6
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow p5 w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (p5 w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let okCur :=
        if hasKillBase p5 s7p then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 p5 p7 w7 s7
      okCur && checkP7Pow p5 w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (p5 w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor p7 then true
  else if Nat.ble (s6 * p7 * (p7 + 2)) (2 * w6 * (p7 - 1) * (p7 + 1)) then true
  else checkP7Pow p5 w6 s6 p7 7 p7 (p7 + 1)

def checkB7Loop (p5 w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 p5 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop p5 w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (p5 p6 w6 s6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble (p6 + 2) b then b else p6 + 2
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop p5 w6 s6 lo7 ub7 150 b7_0

def checkP6Pow (p5 w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let okCur :=
        if hasKillBase p5 s6p then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 p5 p6 w6 s6
      okCur && checkP6Pow p5 w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (p5 skip6 w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.beq p6 skip6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) || hasSmallFactor p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow p5 w5 s5 p6 8 p6 (p6 + 1)

def checkB6Loop (p5 skip6 w5 s5 lo6 ub6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b6 =>
    if Nat.blt ub6 b6 || Nat.ble LIMIT (w5 * b6 * (b6 + 2) * (b6 + 4)) then true
    else
      MOD210_COP.all (fun r6 => checkP6 p5 skip6 w5 s5 lo6 ub6 (b6 + r6)) &&
      checkB6Loop p5 skip6 w5 s5 lo6 ub6 fuel (b6 + 210)

def checkW5 (p5 nxt6 cap6 skip6 w5 s5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    let b := s5 / d5 + 1
    let lo6 := if Nat.ble nxt6 b then b else nxt6
    let ub6_raw := (3 * s5) / d5 + 1
    let ub6 := if Nat.beq cap6 0 then ub6_raw else if Nat.ble cap6 ub6_raw then cap6 else ub6_raw
    let b6_0 := (lo6 / 210) * 210
    checkB6Loop p5 skip6 w5 s5 lo6 ub6 9 b6_0

def checkE5Loop (p5 nxt6 cap6 skip6 w4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * nxt6 * (nxt6 + 2) * (nxt6 + 4)) then true
    else
      let okCur :=
        if hasKillBase p5 s5p then true
        else checkW5 p5 nxt6 cap6 skip6 (w4 * pe5) (s4 * s5p)
      okCur && checkE5Loop p5 nxt6 cap6 skip6 w4 s4 fuel (pe5 * p5) (s5p * p5 + 1)

def checkE4Loop (p5 nxt6 cap6 skip6 w3 s3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * p5 * nxt6 * (nxt6 + 2) * (nxt6 + 4)) then true
    else
      let okCur :=
        if hasKillBase p5 s4p then true
        else checkE5Loop p5 nxt6 cap6 skip6 (w3 * pe4) (s3 * s4p) 9 p5 (p5 + 1)
      okCur && checkE4Loop p5 nxt6 cap6 skip6 w3 s3 fuel (pe4 * 19) (s4p * 19 + 1)

def checkE3Loop (p5 nxt6 cap6 skip6 w2 s2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * 19 * p5 * nxt6 * (nxt6 + 2) * (nxt6 + 4)) then true
    else
      let okCur :=
        if hasKillBase p5 s3p then true
        else checkE4Loop p5 nxt6 cap6 skip6 (w2 * pe3) (s2 * s3p) 11 19 20
      okCur && checkE3Loop p5 nxt6 cap6 skip6 w2 s2 fuel (pe3 * 11) (s3p * 11 + 1)

/- ### Soundness of the checker -/

lemma hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (hp_gt : 29 < p) :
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
  simp [hasSmallFactor, hd 2 (by decide) (by omega), hd 3 (by decide) (by omega), hd 5 (by decide) (by omega), hd 7 (by decide) (by omega), hd 11 (by decide) (by omega), hd 13 (by decide) (by omega), hd 17 (by decide) (by omega), hd 19 (by decide) (by omega), hd 23 (by decide) (by omega), hd 29 (by decide) (by omega)]

lemma hasKillBase_false {p5 s : ℕ} (h7 : ¬ 7 ∣ s) (h11 : ¬ 11 ∣ s) (h19 : ¬ 19 ∣ s) (h5 : ¬ p5 ∣ s) :
    hasKillBase p5 s = false := by
  have mk : ∀ q : ℕ, ¬ q ∣ s → Nat.beq (s % q) 0 = false := by
    intro q hq
    cases hb : Nat.beq (s % q) 0
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) hq
  simp [hasKillBase, mk 7 h7, mk 11 h11, mk 19 h19, mk p5 h5]

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {p5 w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow p5 w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    hasKillBase p5 (powSum q e8) = false →
    ¬ (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 5 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, p5, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hprev, hkill, hE => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte, hkill, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul] at h
      rcases h with ⟨⟨h2, h5⟩, h6⟩
      rcases hE with hE | hE | hE
      · rw [hE] at h2; simp at h2
      · rw [hE] at h5; simp at h5
      · rw [hE] at h6; simp at h6
    · have hdef_k := hprev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow p5 w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hprev hkill hE

lemma checkE8One_sound {p5 w7 s7 p7 p8 E : ℕ}
    (hp8 : p8.Prime) (hp8_gt7 : 7 < p8) (hp78 : p7 < p8)
    (hs7_hi : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (hab : 2 * (w7 * p8) < s7 * (p8 + 1))
    (hE_eq : s7 * (p8 + 1) - 2 * (w7 * p8) = E)
    (hkill8 : hasKillBase p5 (p8 + 1) = false)
    (hchk : checkE8One p5 w7 s7 p7 (2 * w7 - s7) E = true) : False := by
  set d7 := 2 * w7 - s7
  have hd7_pos : 0 < d7 := by omega
  have hmul : d7 * p8 = s7 - E := by
    have hsum : d7 * p8 + s7 * p8 = 2 * w7 * p8 := by
      have : d7 + s7 = 2 * w7 := by omega
      calc d7 * p8 + s7 * p8 = (d7 + s7) * p8 := by ring
        _ = 2 * w7 * p8 := by rw [this]
    have hmul2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    have h2w : 2 * (w7 * p8) = 2 * w7 * p8 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hmul, Nat.mul_mod_right]
  have hdiv : (s7 - E) / d7 = p8 := by rw [← hmul, Nat.mul_div_cancel_left p8 hd7_pos]
  simp only [checkE8One] at hchk
  rw [ble_false hs7_hi, hmod] at hchk
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have h2 : Nat.beq (p8 % 2) 0 = false := by
    cases hb : Nat.beq (p8 % 2) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h3 : Nat.beq (p8 % 3) 0 = false := by
    cases hb : Nat.beq (p8 % 3) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h5 : Nat.beq (p8 % 5) 0 = false := by
    cases hb : Nat.beq (p8 % 5) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h7 : Nat.beq (p8 % 7) 0 = false := by
    cases hb : Nat.beq (p8 % 7) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  rw [ble_false hp78, ble_false hlim, h2, h3, h5, h7, hkill8] at hchk
  simp at hchk

lemma checkW7_d7_ge {p5 p7 w7 s7 : ℕ} (hdef7 : s7 < 2 * w7) (hchk : checkW7 p5 p7 w7 s7 = true) :
    7 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w7 - s7 ≤ 6 := by omega
  rw [Nat.ble_eq_true_of_le hle] at hchk; simp at hchk

lemma checkW7_elim_sound {p5 p7 w7 s7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_gt7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_hi : 6 < s7) (hdef7 : s7 < 2 * w7)
    (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hprev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (hkill : hasKillBase p5 (powSum p8 e8) = false)
    (hchk : checkW7 p5 p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 5 ∨
       s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6) : False := by
  have hd_ge : 7 ≤ 2 * w7 - s7 := checkW7_d7_ge hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 6 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd_pos : 0 < d7 := by omega
  by_cases he1 : e8 = 1
  · subst he1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hkill hE hab
    rw [pow_one] at hlim hE hab
    rcases hchk.1 with ⟨⟨h2, h5⟩, h6⟩
    rcases hE with hE | hE | hE
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 2 < s7) hdef7 hlim hab hE hkill h2
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 5 < s7) hdef7 hlim hab hE hkill h5
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 6 < s7) hdef7 hlim hab hE hkill h6
  · have he2 : 2 ≤ e8 := by omega
    have huq : d7 * p8 < 2 * w7 ∧ 2 * w7 < d7 * (p8 + 1) :=
      unique_q_bounds hp8 he2 hdef7 hab (hprev (e8 - 1) (by omega))
    obtain ⟨hmod_ne, hq_eq⟩ := unique_q_eq hd_pos huq.1 huq.2
    have hlim_q2 : w7 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p8 ^ e8 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp8.pos he2
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have hlim_p7 : w7 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p8 * p8 := Nat.mul_le_mul (le_of_lt hp78) (le_of_lt hp78)
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim_q2, show w7 * p7 * p7 = w7 * (p7 * p7) by ring, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have h2 := hchk.2
    have hc1 : (Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0) = false := by
      simp [ble_false hlim_p7, beq_false hmod_ne]
    rw [hc1] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ← hq_eq] at h2
    have hc2 : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8 * p8)) = false := by
      simp [ble_false hp78, ble_false hlim_q2]
    rw [hc2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE8Pow p5 w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE8Pow_sound 5 hp8.pos hstart e8 he2 hlim hab hprev hkill hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {p5 w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkP7Pow p5 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    hasKillBase p5 (powSum p7 e7) = false →
    checkW7 p5 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, p5, w6, s6, p7, k, hp7, h, e7, hke, hlim, hdef, hkill => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP7Pow p5 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hnext e7 (by omega) hlim hdef hkill

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {p5 w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop p5 w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT → checkP7 p5 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, p5, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_gt7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have h1 : b7 ≤ ub7 := le_trans hb7 hub
    have h2 : w6 * b7 * (b7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w6 hb7) (by omega)) hlim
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

lemma checkW6_sound {p5 p6 w6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp7_gt : 29 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hkill7 : hasKillBase p5 (powSum p7 e7) = false)
    (hchk : checkW6 p5 p6 w6 s6 = true) :
    checkW7 p5 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  set d6 := 2 * w6 - s6
  simp only [checkW6] at hchk
  rw [ble_false hdef6] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble (p6 + 2) (s6 / d6 + 1) then s6 / d6 + 1 else p6 + 2
  have hlo7 : lo7 ≤ p7 := by dsimp only [lo7]; split_ifs <;> omega
  have hab2 : 2 * w6 * (p7 - 1) * (p7 + 1) < s6 * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hub7 : p7 ≤ (2 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 (by omega) hab2)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by have := Nat.div_mul_le_self lo7 210; omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 150 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor_false_of_prime hp7 hp7_gt]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  rw [ble_false hab2] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow p5 w6 s6 p7 7 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 7 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {p5 w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6Pow p5 w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    hasKillBase p5 (powSum p6 e6) = false →
    checkW6 p5 p6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, p5, w5, s5, p6, k, hp6, h, e6, hke, hlim, hdef, hkill => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP6Pow p5 w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hnext e6 (by omega) hlim hdef hkill

lemma checkB6Loop_sound : ∀ (fuel : ℕ) {p5 skip6 w5 s5 lo6 ub6 b6 : ℕ},
    b6 % 210 = 0 → checkB6Loop p5 skip6 w5 s5 lo6 ub6 fuel b6 = true →
    ∀ {p6 : ℕ}, p6.Prime → 7 < p6 → lo6 ≤ p6 → p6 ≤ ub6 → b6 ≤ p6 →
    w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT → checkP6 p5 skip6 w5 s5 lo6 ub6 p6 = true
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB6Loop] at h
  | fuel + 1, p5, skip6, w5, s5, lo6, ub6, b6, hmod, h, p6, hp6, hp6_gt7, hlo, hub, hb6, hlim => by
    simp only [checkB6Loop] at h
    have h1 : b6 ≤ ub6 := le_trans hb6 hub
    have h2 : w5 * b6 * (b6 + 2) * (b6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w5 hb6) (by omega)) (by omega)) hlim
    rw [blt_false h1, ble_false h2] at h
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p6 < b6 + 210
    · have hr : p6 - b6 ∈ MOD210_COP := by
        have hrm : p6 - b6 = p6 % 210 := by omega
        rw [hrm]; exact mod210_cop_of_prime hp6 hp6_gt7
      have := List.all_eq_true.mp h.1 (p6 - b6) hr
      have hadd : b6 + (p6 - b6) = p6 := by omega
      rwa [hadd] at this
    · exact checkB6Loop_sound fuel (by omega) h.2 hp6 hp6_gt7 hlo hub (by omega) hlim

lemma checkW5_sound {p5 nxt6 cap6 skip6 w5 s5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_gt : 29 < p6) (hp6_lo : nxt6 ≤ p6)
    (hp6_cap : cap6 = 0 ∨ p6 ≤ cap6) (hp6_skip : p6 ≠ skip6)
    (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef5 : s5 < 2 * w5)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hkill6 : hasKillBase p5 (powSum p6 e6) = false)
    (hkill7 : hasKillBase p5 (powSum p7 e7) = false)
    (hchk : checkW5 p5 nxt6 cap6 skip6 w5 s5 = true) :
    checkW7 p5 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  set d5 := 2 * w5 - s5
  simp only [checkW5] at hchk
  rw [ble_false hdef5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd5_pos : 0 < d5 := by omega
  have hlo6_div : s5 / d5 + 1 ≤ p6 :=
    div_add_one_le_of_lt hd5_pos (deficient_lower_p hp6.pos he6 hdef5 hdef6)
  set lo6 := if Nat.ble nxt6 (s5 / d5 + 1) then s5 / d5 + 1 else nxt6
  have hlo6 : lo6 ≤ p6 := by dsimp only [lo6]; split_ifs <;> omega
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2) (by omega : 1 < p6 + 4)
      le_rfl hp67 (by omega : p6 + 4 ≤ p8) hab
    have ha1 : (p6 + 2) - 1 = p6 + 1 := by omega
    have ha2 : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha1, ha2] using h0
  have hub6_raw : p6 ≤ (3 * s5) / d5 + 1 :=
    le_div_add_one_of_mul_lt hd5_pos (d_bound_tail3 hdef5 (by omega) hab3)
  set ub6 := if Nat.beq cap6 0 then (3 * s5) / d5 + 1 else if Nat.ble cap6 ((3 * s5) / d5 + 1) then cap6 else (3 * s5) / d5 + 1
  have hub6 : p6 ≤ ub6 := by
    dsimp only [ub6]
    rcases hp6_cap with rfl | hle
    · simp; exact hub6_raw
    · split_ifs <;> omega
  have hb6_le : (lo6 / 210) * 210 ≤ p6 := by have := Nat.div_mul_le_self lo6 210; omega
  have hlim6e : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left (w5 * p6 ^ e6)
      (le_trans hp67 (Nat.le_self_pow (n := e7) (by omega) p7)))
      (le_trans (by omega : p6 + 4 ≤ p8) (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim6 : w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
      (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)))) hlim6e
  have hmod0 : ((lo6 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp6_chk := checkB6Loop_sound 9 hmod0 hchk hp6 (by omega) hlo6 hub6 hb6_le hlim6
  simp only [checkP6] at hp6_chk
  have hne_skip : Nat.beq p6 skip6 = false := beq_false hp6_skip
  have hf : (Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.beq p6 skip6 ||
      Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) || hasSmallFactor p6) = false := by
    simp [blt_false hlo6, blt_false hub6, hne_skip, ble_false hlim6, hasSmallFactor_false_of_prime hp6 hp6_gt]
  rw [hf] at hp6_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp6_chk
  rw [ble_false hab3] at hp6_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp6_chk
  have hstart : checkP6Pow p5 w5 s5 p6 8 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hp6_chk
  have hw6_chk := checkP6Pow_sound 8 hp6.pos hstart e6 he6 hlim6e hdef6 hkill6
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hw6_chk

lemma checkE5Loop_sound : ∀ (fuel : ℕ) {p5 nxt6 cap6 skip6 w4 s4 k : ℕ},
    0 < p5 → checkE5Loop p5 nxt6 cap6 skip6 w4 s4 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5, k ≤ e5 →
    w4 * p5 ^ e5 * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT →
    hasKillBase p5 (powSum p5 e5) = false →
    checkW5 p5 nxt6 cap6 skip6 (w4 * p5 ^ e5) (s4 * powSum p5 e5) = true
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkE5Loop] at h
  | fuel + 1, p5, nxt6, cap6, skip6, w4, s4, k, hp5pos, h, e5, hke, hlim, hk5 => by
    simp only [checkE5Loop] at h
    have hlim_k : w4 * p5 ^ k * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (nxt6 + 4) (Nat.mul_le_mul_right (nxt6 + 2)
        (Nat.mul_le_mul_right nxt6 (Nat.mul_le_mul_left w4 (Nat.pow_le_pow_right hp5pos hke))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5 = k
    · subst heq; have h1 := h.1; rw [hk5] at h1; simpa using h1
    · have hnext : checkE5Loop p5 nxt6 cap6 skip6 w4 s4 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE5Loop_sound fuel hp5pos hnext e5 (by omega) hlim hk5

lemma checkE4Loop_sound : ∀ (fuel : ℕ) {p5 nxt6 cap6 skip6 w3 s3 k : ℕ},
    0 < p5 → checkE4Loop p5 nxt6 cap6 skip6 w3 s3 fuel (19 ^ k) (powSum 19 k) = true →
    ∀ e4 e5, k ≤ e4 → 1 ≤ e5 →
    w3 * 19 ^ e4 * p5 ^ e5 * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT →
    hasKillBase p5 (powSum 19 e4) = false → hasKillBase p5 (powSum p5 e5) = false →
    checkW5 p5 nxt6 cap6 skip6 (w3 * 19 ^ e4 * p5 ^ e5) (s3 * powSum 19 e4 * powSum p5 e5) = true
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE4Loop] at h
  | fuel + 1, p5, nxt6, cap6, skip6, w3, s3, k, hp5pos, h, e4, e5, hke, he5, hlim, hk4, hk5 => by
    simp only [checkE4Loop] at h
    have hlim_k : w3 * 19 ^ k * p5 * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT := by
      have h4 : 19 ^ k ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) hke
      have h5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) p5
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (nxt6 + 4) (Nat.mul_le_mul_right (nxt6 + 2)
        (Nat.mul_le_mul_right nxt6 (Nat.mul_le_mul (Nat.mul_le_mul_left w3 h4) h5)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq; have h1 := h.1; rw [hk4] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hstart : checkE5Loop p5 nxt6 cap6 skip6 (w3 * 19 ^ e4) (s3 * powSum 19 e4) 9 (p5 ^ 1) (powSum p5 1) = true := by simpa [pow_one, powSum] using h1
      exact checkE5Loop_sound 9 hp5pos hstart e5 he5 hlim hk5
    · have hnext : checkE4Loop p5 nxt6 cap6 skip6 w3 s3 fuel (19 ^ (k + 1)) (powSum 19 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE4Loop_sound fuel hp5pos hnext e4 e5 (by omega) he5 hlim hk4 hk5

lemma checkE3Loop_sound : ∀ (fuel : ℕ) {p5 nxt6 cap6 skip6 w2 s2 k : ℕ},
    0 < p5 → checkE3Loop p5 nxt6 cap6 skip6 w2 s2 fuel (11 ^ k) (powSum 11 k) = true →
    ∀ e3 e4 e5, k ≤ e3 → 1 ≤ e4 → 1 ≤ e5 →
    w2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT →
    hasKillBase p5 (powSum 11 e3) = false → hasKillBase p5 (powSum 19 e4) = false →
    hasKillBase p5 (powSum p5 e5) = false →
    checkW5 p5 nxt6 cap6 skip6 (w2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5)
      (s2 * powSum 11 e3 * powSum 19 e4 * powSum p5 e5) = true
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [checkE3Loop] at h
  | fuel + 1, p5, nxt6, cap6, skip6, w2, s2, k, hp5pos, h, e3, e4, e5, hke, he4, he5, hlim, hk3, hk4, hk5 => by
    simp only [checkE3Loop] at h
    have hlim_k : w2 * 11 ^ k * 19 * p5 * nxt6 * (nxt6 + 2) * (nxt6 + 4) < LIMIT := by
      have h3 : 11 ^ k ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) hke
      have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
      have h5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) p5
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (nxt6 + 4) (Nat.mul_le_mul_right (nxt6 + 2)
        (Nat.mul_le_mul_right nxt6 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w2 h3) h4) h5)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3 = k
    · subst heq; have h1 := h.1; rw [hk3] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hstart : checkE4Loop p5 nxt6 cap6 skip6 (w2 * 11 ^ e3) (s2 * powSum 11 e3) 11 (19 ^ 1) (powSum 19 1) = true := by simpa [pow_one, powSum] using h1
      exact checkE4Loop_sound 11 hp5pos hstart e4 e5 he4 he5 hlim hk4 hk5
    · have hnext : checkE3Loop p5 nxt6 cap6 skip6 w2 s2 fuel (11 ^ (k + 1)) (powSum 11 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE3Loop_sound fuel hp5pos hnext e3 e4 e5 (by omega) he4 he5 hlim hk3 hk4 hk5

/- ### Kernel certificates for `g37` (`p5=37, e2∈[1,13], nxt6=39, cap6=0, skip6=0`) -/

theorem ok_g37_e2_1 : checkE3Loop 37 39 0 0 63 104 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_3 : checkE3Loop 37 39 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_4 : checkE3Loop 37 39 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_6 : checkE3Loop 37 39 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_7 : checkE3Loop 37 39 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_10 : checkE3Loop 37 39 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_12 : checkE3Loop 37 39 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel
theorem ok_g37_e2_13 : checkE3Loop 37 39 0 0 872001093663 1469483324504 13 11 12 = true := by decide +kernel

lemma split_g37_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 14 ≤ e2) (h2 : e2 ≠ 2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 ∨ e2 = 13 := by
  have hlt : e2 < 14 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g37 {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 14 ≤ e2) (hp6_lo : 39 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 37 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 37 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 37 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 37 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 37 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot37_s7 : ¬ 37 ∣ s7) :
    checkW7 37 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 37 ^ e5 * 39 * 41 * 43 < LIMIT := by
    have h6 : 39 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 41 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 43 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 37 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot37_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 37 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot37_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 37 (powSum 37 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot37_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 37 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot37_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 37 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot37_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne2 : e2 ≠ 2 := by
    rintro rfl; have hq : 19 ∣ powSum 7 2 := ⟨3, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 ∨ e2 = 13 := split_g37_e2 he2 he2_big he2_ne2 he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 1 = 63 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 1 = 104 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 1) (powSum 3 2 * powSum 7 1) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_1
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 13 = 872001093663 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 13 = 1469483324504 := by decide
    have hok : checkE3Loop 37 39 0 0 (3 ^ 2 * 7 ^ 13) (powSum 3 2 * powSum 7 13) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g37_e2_13
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 37) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ### Kernel certificates for `g43` (`p5=43, e2∈[1,13], nxt6=45, cap6=0, skip6=0`) -/

theorem ok_g43_e2_1 : checkE3Loop 43 45 0 0 63 104 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_3 : checkE3Loop 43 45 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_4 : checkE3Loop 43 45 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_6 : checkE3Loop 43 45 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_7 : checkE3Loop 43 45 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_10 : checkE3Loop 43 45 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_12 : checkE3Loop 43 45 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel
theorem ok_g43_e2_13 : checkE3Loop 43 45 0 0 872001093663 1469483324504 13 11 12 = true := by decide +kernel

lemma split_g43_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 14 ≤ e2) (h2 : e2 ≠ 2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 ∨ e2 = 13 := by
  have hlt : e2 < 14 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g43 {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 14 ≤ e2) (hp6_lo : 45 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 43 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 43 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 43 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 43 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 43 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 43 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 43 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot43_s7 : ¬ 43 ∣ s7) :
    checkW7 43 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 43 ^ e5 * 45 * 47 * 49 < LIMIT := by
    have h6 : 45 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 47 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 49 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 43 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot43_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 43 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot43_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 43 (powSum 43 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot43_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 43 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot43_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 43 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot43_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne2 : e2 ≠ 2 := by
    rintro rfl; have hq : 19 ∣ powSum 7 2 := ⟨3, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 ∨ e2 = 13 := split_g43_e2 he2 he2_big he2_ne2 he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 1 = 63 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 1 = 104 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 1) (powSum 3 2 * powSum 7 1) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_1
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 13 = 872001093663 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 13 = 1469483324504 := by decide
    have hok : checkE3Loop 43 45 0 0 (3 ^ 2 * 7 ^ 13) (powSum 3 2 * powSum 7 13) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g43_e2_13
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 43) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ### Kernel certificates for `g53_7cb` (`p5=53, e2∈[3,12], nxt6=55, cap6=0, skip6=0`) -/

theorem ok_g53_7cb_e2_3 : checkE3Loop 53 55 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g53_7cb_e2_4 : checkE3Loop 53 55 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g53_7cb_e2_6 : checkE3Loop 53 55 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g53_7cb_e2_7 : checkE3Loop 53 55 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g53_7cb_e2_10 : checkE3Loop 53 55 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g53_7cb_e2_12 : checkE3Loop 53 55 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel

lemma split_g53_7cb_e2 {e2 : ℕ} (hlo : 3 ≤ e2) (hhi : ¬ 13 ≤ e2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g53_7cb {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 3 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 13 ≤ e2) (hp6_lo : 55 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 53 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 53 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 53 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 53 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 53 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 53 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 53 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot53_s7 : ¬ 53 ∣ s7) :
    checkW7 53 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 53 ^ e5 * 55 * 57 * 59 < LIMIT := by
    have h6 : 55 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 57 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 59 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 53 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot53_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 53 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot53_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 53 (powSum 53 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot53_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 53 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot53_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 53 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot53_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := split_g53_7cb_e2 he2 he2_big he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 53 55 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g53_7cb_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 53) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ### Kernel certificates for `g59_7cb` (`p5=59, e2∈[3,12], nxt6=61, cap6=0, skip6=0`) -/

theorem ok_g59_7cb_e2_3 : checkE3Loop 59 61 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g59_7cb_e2_4 : checkE3Loop 59 61 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g59_7cb_e2_6 : checkE3Loop 59 61 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g59_7cb_e2_7 : checkE3Loop 59 61 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g59_7cb_e2_10 : checkE3Loop 59 61 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g59_7cb_e2_12 : checkE3Loop 59 61 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel

lemma split_g59_7cb_e2 {e2 : ℕ} (hlo : 3 ≤ e2) (hhi : ¬ 13 ≤ e2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g59_7cb {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 3 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 13 ≤ e2) (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 59 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 59 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 59 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 59 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 59 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 59 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 59 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot59_s7 : ¬ 59 ∣ s7) :
    checkW7 59 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 59 ^ e5 * 61 * 63 * 65 < LIMIT := by
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 59 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot59_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 59 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot59_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 59 (powSum 59 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot59_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 59 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot59_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 59 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot59_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := split_g59_7cb_e2 he2 he2_big he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 59 61 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g59_7cb_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 59) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ### Kernel certificates for `g67_7cb` (`p5=67, e2∈[3,12], nxt6=69, cap6=0, skip6=0`) -/

theorem ok_g67_7cb_e2_3 : checkE3Loop 67 69 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g67_7cb_e2_4 : checkE3Loop 67 69 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g67_7cb_e2_6 : checkE3Loop 67 69 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g67_7cb_e2_7 : checkE3Loop 67 69 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g67_7cb_e2_10 : checkE3Loop 67 69 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g67_7cb_e2_12 : checkE3Loop 67 69 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel

lemma split_g67_7cb_e2 {e2 : ℕ} (hlo : 3 ≤ e2) (hhi : ¬ 13 ≤ e2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g67_7cb {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 3 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 13 ≤ e2) (hp6_lo : 69 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 67 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 67 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 67 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 67 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 67 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot67_s7 : ¬ 67 ∣ s7) :
    checkW7 67 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 67 ^ e5 * 69 * 71 * 73 < LIMIT := by
    have h6 : 69 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 71 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 73 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 67 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot67_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 67 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot67_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 67 (powSum 67 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot67_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 67 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot67_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 67 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot67_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := split_g67_7cb_e2 he2 he2_big he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 67 69 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g67_7cb_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 67) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ### Kernel certificates for `g71_7cb` (`p5=71, e2∈[3,12], nxt6=73, cap6=0, skip6=0`) -/

theorem ok_g71_7cb_e2_3 : checkE3Loop 71 73 0 0 3087 5200 13 11 12 = true := by decide +kernel
theorem ok_g71_7cb_e2_4 : checkE3Loop 71 73 0 0 21609 36413 13 11 12 = true := by decide +kernel
theorem ok_g71_7cb_e2_6 : checkE3Loop 71 73 0 0 1058841 1784341 13 11 12 = true := by decide +kernel
theorem ok_g71_7cb_e2_7 : checkE3Loop 71 73 0 0 7411887 12490400 13 11 12 = true := by decide +kernel
theorem ok_g71_7cb_e2_10 : checkE3Loop 71 73 0 0 2542277241 4284207941 13 11 12 = true := by decide +kernel
theorem ok_g71_7cb_e2_12 : checkE3Loop 71 73 0 0 124571584809 209926189213 13 11 12 = true := by decide +kernel

lemma split_g71_7cb_e2 {e2 : ℕ} (hlo : 3 ≤ e2) (hhi : ¬ 13 ≤ e2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_all_g71_7cb {n w7 s7 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 3 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 13 ≤ e2) (hp6_lo : 73 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 71 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 71 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 71 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 71 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 71 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum 71 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 71 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot71_s7 : ¬ 71 ∣ s7) :
    checkW7 71 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * 71 ^ e5 * 73 * 75 * 77 < LIMIT := by
    have h6 : 73 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 75 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 77 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill3 : hasKillBase 71 (powSum 11 e3) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
      (fun h0 => hnot71_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _) _))
  have hkill4 : hasKillBase 71 (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot71_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase 71 (powSum 71 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot71_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase 71 (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot71_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase 71 (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot7_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot11_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot71_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by decide⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 ∨ e2 = 12 := split_g71_7cb_e2 he2 he2_big he2_ne5 he2_ne8 he2_ne9 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · have hw2 : 3 ^ 2 * 7 ^ 3 = 3087 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 3 = 5200 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 3) (powSum 3 2 * powSum 7 3) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_3
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 4 = 21609 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 4 = 36413 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 4) (powSum 3 2 * powSum 7 4) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_4
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 6 = 1058841 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 6 = 1784341 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 6) (powSum 3 2 * powSum 7 6) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_6
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 7 = 7411887 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 7 = 12490400 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 7) (powSum 3 2 * powSum 7 7) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_7
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 10 = 2542277241 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 10 = 4284207941 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 10) (powSum 3 2 * powSum 7 10) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_10
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw2 : 3 ^ 2 * 7 ^ 12 = 124571584809 := by norm_num
    have hs2 : powSum 3 2 * powSum 7 12 = 209926189213 := by decide
    have hok : checkE3Loop 71 73 0 0 (3 ^ 2 * 7 ^ 12) (powSum 3 2 * powSum 7 12) 13 (11 ^ 1) (powSum 11 1) = true := by
      rw [hw2, hs2]; simpa [pow_one, powSum] using ok_g71_7cb_e2_12
    have hw5_chk := checkE3Loop_sound 13 (by decide : 0 < 71) hok e3 e4 e5 he3 he4 he5 hlim2 hkill3 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo (Or.inl rfl) (by omega) hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ## Section 5: Zero-split `p6`/`p7` bounds, kill divisibility (`d7 ≥ 7`), and `CovBad` lifting to `w7` -/

def okP7Small (p5 : ℕ) : Bool :=
  (List.range 210).all (fun p6 =>
    if Nat.blt p6 (p5 + 2) || Nat.ble (2 * (13167 * p5 * p6)) (24960 * (p5 + 1) * (p6 + 1)) then true
    else Nat.ble ((2 * (24960 * (p5 + 1) * (p6 + 1))) / (2 * (13167 * p5 * p6) - 24960 * (p5 + 1) * (p6 + 1)) + 1) 3531869)

lemma ok_p7_small_all : [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71].all okP7Small = true := by decide

lemma p7_le_of_all_one {p5 p6 p7 p8 e7 e8 : ℕ}
    (hp5_mem : p5 ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ))
    (hp6_lo : p5 + 2 ≤ p6) (hp6_lt : p6 < 210)
    (hp7 : p7.Prime) (hp7_ge3 : 3 ≤ p7) (hp8 : p8.Prime) (hp78 : p7 + 2 ≤ p8)
    (hdef6 : 24960 * (p5 + 1) * (p6 + 1) < 2 * (13167 * p5 * p6))
    (hab : 2 * (13167 * p5 * p6 * p7 ^ e7 * p8 ^ e8) < 24960 * (p5 + 1) * (p6 + 1) * powSum p7 e7 * powSum p8 e8) :
    p7 ≤ 3531869 := by
  have h1 := List.all_eq_true.mp ok_p7_small_all p5 hp5_mem
  have h2 := List.all_eq_true.mp h1 p6 (List.mem_range.mpr hp6_lt)
  simp only [blt_false hp6_lo, ble_false hdef6, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
  have hub_cap : (2 * (24960 * (p5 + 1) * (p6 + 1))) / (2 * (13167 * p5 * p6) - 24960 * (p5 + 1) * (p6 + 1)) + 1 ≤ 3531869 :=
    Nat.le_of_ble_eq_true h2
  have hab2 : 2 * (13167 * p5 * p6) * (p7 - 1) * (p7 + 1) < (24960 * (p5 + 1) * (p6 + 1)) * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hd6_pos : 0 < 2 * (13167 * p5 * p6) - 24960 * (p5 + 1) * (p6 + 1) := by omega
  have hub7 : p7 ≤ (2 * (24960 * (p5 + 1) * (p6 + 1))) / (2 * (13167 * p5 * p6) - 24960 * (p5 + 1) * (p6 + 1)) + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 hp7_ge3 hab2)
  exact le_trans hub7 hub_cap

lemma d7_mul_p8_lt {w7 s7 p8 e8 : ℕ} (hp8 : 1 < p8) (hdef : s7 < 2 * w7)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8) :
    (2 * w7 - s7) * p8 < 2 * w7 := by
  have h1 : 2 * w7 * (p8 - 1) < s7 * p8 := ab_tail1 hp8 hp8 le_rfl hab
  have h6 : 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * p8 := by
    have : (p8 - 1) + 1 = p8 := by omega
    calc 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * ((p8 - 1) + 1) := by ring
      _ = 2 * w7 * p8 := by rw [this]
  have h7 : (2 * w7 - s7) * p8 + s7 * p8 = 2 * w7 * p8 := by
    have : (2 * w7 - s7) + s7 = 2 * w7 := by omega
    calc (2 * w7 - s7) * p8 + s7 * p8 = ((2 * w7 - s7) + s7) * p8 := by ring
      _ = 2 * w7 * p8 := by rw [this]
  omega

lemma not_dvd_of_lt7 {q w s : ℕ} (hq : 7 ≤ q) (hdef : s < 2 * w) (hlt : ¬ 7 ≤ 2 * w - s) (hqw : q ∣ w) : ¬ q ∣ s := by
  intro hqs
  have hqd : q ∣ 2 * w - s := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
  have hle : q ≤ 2 * w - s := Nat.le_of_dvd (Nat.sub_pos_of_lt hdef) hqd
  omega

lemma not_dvd_of_E_2_5_6 {q n sn : ℕ} (hq : 7 ≤ q) (hqn : q ∣ n)
    (hE : sn - 2 * n = 2 ∨ sn - 2 * n = 5 ∨ sn - 2 * n = 6) : ¬ q ∣ sn := by
  intro hqs
  have hqE : q ∣ sn - 2 * n := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
  rcases hE with h | h | h <;> (rw [h] at hqE; have := Nat.le_of_dvd (by decide) hqE; omega)

lemma coprime_w4_gt19 {q : ℕ} (e2 e3 e4 : ℕ) (hq : q.Prime) (hq19 : 19 < q) :
    Nat.Coprime (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt (by decide) hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq19)

lemma covBad_of_w7 {e2 e3 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_lo : 37 ≤ p5) (hp5_le : p5 ≤ 71)
    (hp56 : p5 + 2 ≤ p6) (hp6_le : p6 ≤ 113928)
    (hp67 : p6 + 2 ≤ p7) (hp7_le : p7 ≤ 3531869) :
    ∃ U7, CovBad BADBASE (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      89 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  have hcov4 := covBad_lift_base e2 e3 e4 he2 he3 he4
  set w4 := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * 11786
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
    (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hU4_ge : 11786 ≤ U4 :=
    Nat.le_mul_of_pos_left 11786 (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
  have hrat4 : 89 * w4 ≤ 100 * U4 := by
    have hbase : 89 * 13167 ≤ 100 * 11786 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * 13167 = w4 := by
      have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
      have h11p : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
      have h19p : 19 ^ 1 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * 13167
          = 3 ^ 2 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * (19 ^ 1 * 19 ^ (e4 - 1)) := by ring
        _ = w4 := by dsimp only [w4]; rw [h7p, h11p, h19p]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * (89 * 13167) = 89 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) * (100 * 11786) = 100 * U4 by dsimp only [U4]; ring]
  have hcov5 := covBad_lift_new_prime_pow hp5 hw4_pos (coprime_w4_gt19 e2 e3 e4 hp5 (by linarith only [hp5_lo]))
    hcov4 bad_le bad_run (by linarith only [hp5_le, hU4_ge] : (2 + 1) * p5 + 6 ≤ U4) e5
  set w5 := w4 * p5 ^ e5
  set U5 := p5 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5)
  have hU5_ge : 436082 ≤ U5 := by
    have h2 : 436082 = 37 * 11786 := by norm_num
    rw [h2]; exact Nat.mul_le_mul (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)) hU4_ge
  have hrat5 : 89 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (p5 ^ e5) hrat4
    linarith only [h1, show p5 ^ e5 * (89 * w4) = 89 * w5 by dsimp [w5]; ring,
      show p5 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hcop56p : Nat.Coprime w5 p6 :=
    Nat.Coprime.mul_left (coprime_w4_gt19 e2 e3 e4 hp6 (by linarith only [hp5_lo, hp56]))
      (coprime_pow_prime_of_lt hp5 hp6 (by linarith only [hp56]))
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le bad_run
    (by linarith only [hp6_le, hU5_ge] : (2 + 1) * p6 + 6 ≤ U5) e6
  set w6 := w5 * p6 ^ e6
  set U6 := p6 ^ e6 * U5
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hU6_ge : 17007198 ≤ U6 := by
    have h2 : 17007198 = (37 + 2) * 436082 := by norm_num
    rw [h2]; exact Nat.mul_le_mul (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)) hU5_ge
  have hrat6 : 89 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (89 * w5) = 89 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w4_gt19 e2 e3 e4 hp7 (by linarith only [hp5_lo, hp56, hp67]))
      (coprime_pow_prime_of_lt hp5 hp7 (by linarith only [hp56, hp67])))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le bad_run
    (by linarith only [hp7_le, hU6_ge] : (2 + 1) * p7 + 6 ≤ U6) e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 89 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (89 * w6) = 89 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

/- ## Section 6: Shared main assembly & dispatch for `3_693_19_41c` -/

lemma main_factored {n e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp5 : p5.Prime) (hp5_lo : 37 ≤ p5) (hp5_le : p5 ≤ 71)
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp56 : p5 + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hcheck :
      let w5 := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5
      let s5 := powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum p5 e5
      let w7 := w5 * p6 ^ e6 * p7 ^ e7
      let s7 := s5 * powSum p6 e6 * powSum p7 e7
      s5 < 2 * w5 → s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) → s7 < 2 * w7 →
      2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 →
      ¬ 7 ∣ s7 → ¬ 11 ∣ s7 → ¬ 19 ∣ s7 → ¬ p5 ∣ s7 →
      checkW7 p5 p7 w7 s7 = true) :
    n.Pseudoperfect := by
  set w4 := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4
  set s4 := powSum 3 2 * powSum 7 e2 * powSum 11 e3 * powSum 19 e4
  set w5 := w4 * p5 ^ e5
  set s5 := s4 * powSum p5 e5
  set w6 := w5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  set w7 := w6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
    (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop45p : Nat.Coprime w4 p5 := coprime_w4_gt19 e2 e3 e4 hp5 (by linarith only [hp5_lo])
  have hcop45 : Nat.Coprime w4 (p5 ^ e5) := hcop45p.pow_right e5
  have hcop56p : Nat.Coprime w5 p6 :=
    Nat.Coprime.mul_left (coprime_w4_gt19 e2 e3 e4 hp6 (by linarith only [hp5_lo, hp56]))
      (coprime_pow_prime_of_lt hp5 hp6 (by linarith only [hp56]))
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w4_gt19 e2 e3 e4 hp7 (by linarith only [hp5_lo, hp56, hp67]))
      (coprime_pow_prime_of_lt hp5 hp7 (by linarith only [hp56, hp67])))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_w4_gt19 e2 e3 e4 hp8 (by linarith only [hp5_lo, hp56, hp67, hp78]))
      (coprime_pow_prime_of_lt hp5 hp8 (by linarith only [hp56, hp67, hp78])))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig4 : sigma 1 w4 = s4 := by
    have hc1 : Nat.Coprime (3 ^ 2) (7 ^ e2) := (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 ^ 2 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 ^ 2 * 7 ^ e2 * 11 ^ e3) (19 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    dsimp only [w4, s4]
    rw [sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    rw [← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma (by decide : Nat.Prime 19)]
  have hsig5 : sigma 1 w5 = s5 := by dsimp only [w5, s5]; rw [sigma_mul_coprime hcop45, hsig4, powSum_eq_sigma hp5]
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hsig_n : sigma 1 n = s7 * powSum p8 e8 := by rw [hn_eq, sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one hb))
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]
    exact hdef_of_fac hw5_pos (hgt1_mul (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7)) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; dsimp only [w5, w4]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]
    exact hdef_of_fac hw6_pos (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; dsimp only [w6, w5, w4]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]
    exact hdef_of_fac hw7_pos (hgt1_pow hp8.one_lt he8) hn_eq
  have hdef_prev8 : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j) := by
    intro j hjlt
    by_cases hj0 : j = 0
    · subst hj0; simpa [powSum] using hdef7
    · have hcopj : Nat.Coprime w7 (p8 ^ j) := hcop78p.pow_right j
      have hsigj : sigma 1 (w7 * p8 ^ j) = s7 * powSum p8 j := by
        rw [sigma_mul_coprime hcopj, hsig7, powSum_eq_sigma hp8]
      rw [← hsigj]
      have hpow_eq : n = (w7 * p8 ^ j) * p8 ^ (e8 - j) := by
        rw [mul_assoc w7, ← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
        exact hn_eq
      exact hdef_of_fac (Nat.mul_pos hw7_pos (pow_pos hp8.pos j)) (hgt1_pow hp8.one_lt (Nat.sub_pos_of_lt hjlt)) hpow_eq
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig_n, hn_eq] at h2n
  have hp6_le : p6 ≤ 113928 := by
    by_contra hgt
    have hge : 113929 ≤ p6 := Nat.lt_of_not_le hgt
    have h6 : 113929 ≤ p6 ^ e6 := le_trans hge (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 113929 ≤ p7 ^ e7 := le_trans (by linarith only [hge, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 113929 ≤ p8 ^ e8 := le_trans (by linarith only [hge, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hw5_lt : w5 * (113929 * 113929 * 113929) < LIMIT := by
      have hmul : w5 * (113929 * 113929 * 113929) ≤ n := by
        rw [hn_eq]; dsimp only [w7, w6, w5, w4]
        have : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
            (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h6 h7) h8)
      exact lt_of_le_of_lt hmul hsize
    have he2_1 : e2 = 1 := by
      by_contra hne; have h2 : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 7 * 487179 ≤ w5 := by
        have h1 : 3 ^ 2 * 7 ^ 2 * 11 * 19 * 37 ≤ w5 := by
          dsimp only [w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2)
            (Nat.le_self_pow (Nat.ne_of_gt he3) 11)) (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5))
        have h0 : 7 * 487179 = 3 ^ 2 * 7 ^ 2 * 11 * 19 * 37 := by norm_num
        rw [h0]; exact h1
      have hbig := Nat.mul_le_mul_right (113929 * 113929 * 113929) hw
      exact absurd (lt_of_le_of_lt hbig hw5_lt) (by norm_num [LIMIT])
    have he3_1 : e3 = 1 := by
      by_contra hne; have h3 : 11 ^ 2 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 11 * 487179 ≤ w5 := by
        have h1 : 3 ^ 2 * 7 * 11 ^ 2 * 19 * 37 ≤ w5 := by
          dsimp only [w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) h3) (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5))
        have h0 : 11 * 487179 = 3 ^ 2 * 7 * 11 ^ 2 * 19 * 37 := by norm_num
        rw [h0]; exact h1
      have hbig := Nat.mul_le_mul_right (113929 * 113929 * 113929) hw
      exact absurd (lt_of_le_of_lt hbig hw5_lt) (by norm_num [LIMIT])
    have he4_1 : e4 = 1 := by
      by_contra hne; have h4 : 19 ^ 2 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 19 * 487179 ≤ w5 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 ^ 2 * 37 ≤ w5 := by
          dsimp only [w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) (Nat.le_self_pow (Nat.ne_of_gt he3) 11)) h4)
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5))
        have h0 : 19 * 487179 = 3 ^ 2 * 7 * 11 * 19 ^ 2 * 37 := by norm_num
        rw [h0]; exact h1
      have hbig := Nat.mul_le_mul_right (113929 * 113929 * 113929) hw
      exact absurd (lt_of_le_of_lt hbig hw5_lt) (by norm_num [LIMIT])
    have he5_1 : e5 = 1 := by
      by_contra hne; have h5 : 37 ^ 2 ≤ p5 ^ e5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5.pos (by omega))
      have hw : 37 * 487179 ≤ w5 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 * 37 ^ 2 ≤ w5 := by
          dsimp only [w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
            (Nat.le_self_pow (Nat.ne_of_gt he4) 19)) h5
        have h0 : 37 * 487179 = 3 ^ 2 * 7 * 11 * 19 * 37 ^ 2 := by norm_num
        rw [h0]; exact h1
      have hbig := Nat.mul_le_mul_right (113929 * 113929 * 113929) hw
      exact absurd (lt_of_le_of_lt hbig hw5_lt) (by norm_num [LIMIT])
    have hab3 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt
      (by decide : 1 < 113929) (by decide : 1 < 113931) (by decide : 1 < 113933)
      hge (by linarith only [hge, hp67]) (by linarith only [hge, hp67, hp78]) hab_raw
    have hw5_eq : w5 = 13167 * p5 := by dsimp only [w5, w4]; rw [he2_1, he3_1, he4_1, he5_1]; ring
    have hs5_eq : s5 = 24960 * (p5 + 1) := by dsimp only [s5, s4]; rw [he2_1, he3_1, he4_1, he5_1]; simp only [powSum]; ring
    rw [hw5_eq, hs5_eq] at hab3
    have hmono : (p5 + 1) * 37 ≤ (37 + 1) * p5 := by nlinarith only [hp5_lo]
    have hmul1 : 2 * (13167 * p5) * 113928 * 113930 * 113932 * 37 <
        24960 * ((p5 + 1) * 37) * 113929 * 113931 * 113933 := by
      have hpos : 0 < 37 := by decide
      have := Nat.mul_lt_mul_of_pos_right hab3 hpos
      have hL : 2 * (13167 * p5) * (113929 - 1) * (113931 - 1) * (113933 - 1) * 37 =
          2 * (13167 * p5) * 113928 * 113930 * 113932 * 37 := by ring
      have hR : 24960 * (p5 + 1) * 113929 * 113931 * 113933 * 37 =
          24960 * ((p5 + 1) * 37) * 113929 * 113931 * 113933 := by ring
      linarith only [this, hL, hR]
    have hmul2 : 24960 * ((p5 + 1) * 37) * 113929 * 113931 * 113933 ≤
        24960 * ((37 + 1) * p5) * 113929 * 113931 * 113933 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)))
    have hbase : 24960 * (37 + 1) * 113929 * 113931 * 113933 ≤
        2 * 13167 * 37 * 113928 * 113930 * 113932 := by norm_num
    have hcmp := Nat.mul_le_mul_right p5 hbase
    have hA : 2 * (13167 * p5) * 113928 * 113930 * 113932 * 37 =
        (2 * 13167 * 37 * 113928 * 113930 * 113932) * p5 := by ring
    have hB : 24960 * ((37 + 1) * p5) * 113929 * 113931 * 113933 =
        (24960 * (37 + 1) * 113929 * 113931 * 113933) * p5 := by ring
    linarith only [hmul1, hmul2, hcmp, hA, hB]
  have hp7_le : p7 ≤ 3531869 := by
    by_contra hgt
    have hge : 3531870 ≤ p7 := Nat.lt_of_not_le hgt
    have h7 : 3531870 ≤ p7 ^ e7 := le_trans hge (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 3531870 ≤ p8 ^ e8 := le_trans (by linarith only [hge, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hw6_lt : w6 * (3531870 * 3531870) < LIMIT := by
      have hmul : w6 * (3531870 * 3531870) ≤ n := by
        rw [hn_eq]; dsimp only [w7, w6, w5, w4]
        have : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
            (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6) * (p7 ^ e7 * p8 ^ e8) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h7 h8)
      exact lt_of_le_of_lt hmul hsize
    have he2_1 : e2 = 1 := by
      by_contra hne; have h2 : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 7 * 18999981 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 ^ 2 * 11 * 19 * 37 * (37 + 2) ≤ w6 := by
          dsimp only [w6, w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2)
            (Nat.le_self_pow (Nat.ne_of_gt he3) 11)) (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)))
            (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
        have h0 : 7 * 18999981 = 3 ^ 2 * 7 ^ 2 * 11 * 19 * 37 * (37 + 2) := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have he3_1 : e3 = 1 := by
      by_contra hne; have h3 : 11 ^ 2 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 11 * 18999981 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 * 11 ^ 2 * 19 * 37 * (37 + 2) ≤ w6 := by
          dsimp only [w6, w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) h3) (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)))
            (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
        have h0 : 11 * 18999981 = 3 ^ 2 * 7 * 11 ^ 2 * 19 * 37 * (37 + 2) := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have he4_1 : e4 = 1 := by
      by_contra hne; have h4 : 19 ^ 2 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 19 * 18999981 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 ^ 2 * 37 * (37 + 2) ≤ w6 := by
          dsimp only [w6, w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) (Nat.le_self_pow (Nat.ne_of_gt he3) 11)) h4)
            (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)))
            (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
        have h0 : 19 * 18999981 = 3 ^ 2 * 7 * 11 * 19 ^ 2 * 37 * (37 + 2) := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have he5_1 : e5 = 1 := by
      by_contra hne; have h5 : 37 ^ 2 ≤ p5 ^ e5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5.pos (by omega))
      have hw : 37 * 18999981 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 * 37 ^ 2 * (37 + 2) ≤ w6 := by
          dsimp only [w6, w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
            (Nat.le_self_pow (Nat.ne_of_gt he4) 19)) h5)
            (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
        have h0 : 37 * 18999981 = 3 ^ 2 * 7 * 11 * 19 * 37 ^ 2 * (37 + 2) := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have he6_1 : e6 = 1 := by
      by_contra hne; have h6 : (37 + 2) ^ 2 ≤ p6 ^ e6 := le_trans (Nat.pow_le_pow_left (by linarith only [hp5_lo, hp56]) 2) (Nat.pow_le_pow_right hp6.pos (by omega))
      have hw : (37 + 2) * 18999981 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 * 37 * (37 + 2) ^ 2 ≤ w6 := by
          dsimp only [w6, w5, w4]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_self_pow (Nat.ne_of_gt he2) 7)) (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
            (Nat.le_self_pow (Nat.ne_of_gt he4) 19)) (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5))) h6
        have h0 : (37 + 2) * 18999981 = 3 ^ 2 * 7 * 11 * 19 * 37 * (37 + 2) ^ 2 := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have hp6_lt210 : p6 < 210 := by
      by_contra h210
      have hge210 : 210 ≤ p6 := not_lt.mp h210
      have hw : 13167 * 37 * 210 ≤ w6 := by
        have h1 : 3 ^ 2 * 7 * 11 * 19 * 37 * 210 ≤ w6 := by
          dsimp only [w6, w5, w4]; rw [he2_1, he3_1, he4_1, he5_1, he6_1]
          simp only [pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hp5_lo) hge210
        have h0 : 13167 * 37 * 210 = 3 ^ 2 * 7 * 11 * 19 * 37 * 210 := by norm_num
        rw [h0]; exact h1
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) hw6_lt) (by norm_num [LIMIT])
    have hw6_eq : w6 = 13167 * p5 * p6 := by dsimp only [w6, w5, w4]; rw [he2_1, he3_1, he4_1, he5_1, he6_1]; ring
    have hs6_eq : s6 = 24960 * (p5 + 1) * (p6 + 1) := by dsimp only [s6, s5, s4]; rw [he2_1, he3_1, he4_1, he5_1, he6_1]; simp only [powSum]; ring
    have hp5_mem : p5 ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ) := by
      have : p5 < 72 := by omega
      interval_cases p5 <;> first | exact absurd hp5 (by decide) | decide
    have hdef6' : 24960 * (p5 + 1) * (p6 + 1) < 2 * (13167 * p5 * p6) := hw6_eq ▸ hs6_eq ▸ hdef6
    have hab' : 2 * (13167 * p5 * p6 * p7 ^ e7 * p8 ^ e8) < 24960 * (p5 + 1) * (p6 + 1) * powSum p7 e7 * powSum p8 e8 := by
      have h1 : w7 * p8 ^ e8 = 13167 * p5 * p6 * p7 ^ e7 * p8 ^ e8 := by dsimp only [w7]; rw [hw6_eq]
      have h2 : s7 * powSum p8 e8 = 24960 * (p5 + 1) * (p6 + 1) * powSum p7 e7 * powSum p8 e8 := by dsimp only [s7]; rw [hs6_eq]
      exact h1 ▸ h2 ▸ hab_raw
    exact hgt (p7_le_of_all_one hp5_mem hp56 hp6_lt210 hp7 (by omega) hp8 hp78 hdef6' hab')
  have h7_w7 : 7 ∣ w7 := by
    have hd : 7 ∣ 7 ^ e2 := dvd_pow_self 7 (Nat.ne_of_gt he2)
    dsimp only [w7, w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w7, w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (Nat.ne_of_gt he4)
    dsimp only [w7, w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have hp5_w7 : p5 ∣ w7 := by
    have hd : p5 ∣ p5 ^ e5 := dvd_pow_self p5 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hd7_ge : 7 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hchk := hcheck hdef5 hdef6 hdef7 hab_raw
      (not_dvd_of_lt7 (by decide) hdef7 hlt h7_w7)
      (not_dvd_of_lt7 (by decide) hdef7 hlt h11_w7)
      (not_dvd_of_lt7 (by decide) hdef7 hlt h19_w7)
      (not_dvd_of_lt7 (by linarith only [hp5_lo]) hdef7 hlt hp5_w7)
    exact hlt (checkW7_d7_ge hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 he2 he3 he4 he5 he6 hp5 hp6 hp7 hp5_lo hp5_le hp56 hp6_le hp67 hp7_le
  have hp8_mul : 7 * p8 < 2 * w7 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right p8 hd7_ge) (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 778999221 ≤ w7 := by
    have h1 : 3 ^ 2 * 7 * 11 * 19 * 37 * (37 + 2) * (37 + 4) ≤ w7 := by
      dsimp only [w7, w6, w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        le_rfl
        (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        (Nat.le_self_pow (Nat.ne_of_gt he3) 11))
        (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
        (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)))
        (le_trans (by linarith only [hp5_lo, hp56]) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)))
        (le_trans (by linarith only [hp5_lo, hp56, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7))
    have h2 : 778999221 = 3 ^ 2 * 7 * 11 * 19 * 37 * (37 + 2) * (37 + 4) := by norm_num
    rw [h2]; exact h1
  have hrat7' : 89 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 6 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le bad_run hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 89 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (89 * w7) = 89 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp5_lo, hp56, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BADBASE := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have hE_cases : E = 2 ∨ E = 5 ∨ E = 6 := by
      simp only [BADBASE, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem
    have hE_sn : s7 * powSum p8 e8 - 2 * n = 2 ∨ s7 * powSum p8 e8 - 2 * n = 5 ∨ s7 * powSum p8 e8 - 2 * n = 6 := by
      have h1 : E = s7 * powSum p8 e8 - 2 * n := by dsimp only [E]; rw [hsig_n]
      rwa [← h1]
    have hnot7_sn : ¬ 7 ∣ s7 * powSum p8 e8 := not_dvd_of_E_2_5_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h7_w7 _) hE_sn
    have hnot11_sn : ¬ 11 ∣ s7 * powSum p8 e8 := not_dvd_of_E_2_5_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h11_w7 _) hE_sn
    have hnot19_sn : ¬ 19 ∣ s7 * powSum p8 e8 := not_dvd_of_E_2_5_6 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h19_w7 _) hE_sn
    have hnotp5_sn : ¬ p5 ∣ s7 * powSum p8 e8 := not_dvd_of_E_2_5_6 (by linarith only [hp5_lo]) (by rw [hn_eq]; exact dvd_mul_of_dvd_left hp5_w7 _) hE_sn
    have hchk := hcheck hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnotp5_sn (dvd_mul_of_dvd_left h _))
    have hs7_hi : 6 < s7 := by
      have h3_ge : 13 = powSum 3 2 := by decide
      have hpos : 1 ≤ powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (powSum_pos 7 e2) (powSum_pos 11 e3)) (powSum_pos 19 e4))
          (powSum_pos p5 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = powSum 3 2 * (powSum 7 e2 * powSum 11 e3 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5, s4]; ring
      nlinarith only [h3_ge, hpos, hmul]
    have hkill8 : hasKillBase p5 (powSum p8 e8) = false :=
      hasKillBase_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot19_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnotp5_sn (dvd_mul_of_dvd_right h0 _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp5_lo, hp56, hp67, hp78]) he8 hs7_hi hdef7
      (hn_eq ▸ hsize) hab_raw hdef_prev8 hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨h41, h47, h7f_53, h7sq_61, h7sq_73⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, hx1_p, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, hx2_p, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, hx3_p, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, hx4_p, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hx1_p with ⟨hx1pr, hx1p, hx1_le, hx1f⟩
  rcases hx2_p with ⟨hx2pr, hx2p, hx2_le, hx2f⟩
  rcases hx3_p with ⟨hx3pr, hx3p, hx3_le, hx3f⟩
  rcases hx4_p with ⟨hx4pr, hx4p, hx4_le, hx4f⟩
  have hx1_p := And.intro hx1pr (And.intro hx1p (And.intro hx1_le hx1f))
  have hx2_p := And.intro hx2pr (And.intro hx2p (And.intro hx2_le hx2f))
  have hx3_p := And.intro hx3pr (And.intro hx3p (And.intro hx3_le hx3f))
  have hx4_p := And.intro hx4pr (And.intro hx4p (And.intro hx4_le hx4f))
  dsimp only at hx1p hx2p hx3p hx4p hx2_le hx3_le hx4_le
  have he1 : x1.2 = 2 := (hx1f rfl).symm
  rcases ys with _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp5_lo, hp5_gt2, hp5, hp5_odd, he5, hp6_lo, hp6_gt2, hp6, hp6_odd, he6, hp67, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, _⟩
    have hys3_fold : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) [(p6, e6), (p7, e7), (p8, e8)] (p5 + 2) :=
      ⟨hp6_lo, hp6_gt2, hp6, hp6_odd, he6, hp67, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, trivial⟩
    by_cases hge53 : 53 ≤ p5
    · by_cases he2_1 : x2.2 = 1
      · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3, 2, true), (7, 1, true), (11, 1, false), (19, 1, false)]
            [x1, x2, x3, x4] :=
          List.Forall₂.cons hx1_p (List.Forall₂.cons ⟨hx2pr, hx2p, hx2_le, fun _ => he2_1.symm⟩
            (List.Forall₂.cons hx3_p (List.Forall₂.cons hx4_p List.Forall₂.nil)))
        have hys4_53 : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) [(p5, e5), (p6, e6), (p7, e7), (p8, e8)] 53 :=
          ⟨hge53, hp5_gt2, hp5, hp5_odd, he5, hys3_fold⟩
        exact h7f_53 [x1, x2, x3, x4] [(p5, e5), (p6, e6), (p7, e7), (p8, e8)] ⟨hxs', hys4_53, rfl⟩ hpc hsize hweird hprim
      · have he2_2 : 2 ≤ x2.2 := by omega
        by_cases hge73 : 73 ≤ p5
        · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
              x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
              [(3, 2, true), (7, 2, false), (11, 1, false), (19, 1, false)]
              [x1, x2, x3, x4] :=
            List.Forall₂.cons hx1_p (List.Forall₂.cons ⟨hx2pr, hx2p, he2_2, fun h => by cases h⟩
              (List.Forall₂.cons hx3_p (List.Forall₂.cons hx4_p List.Forall₂.nil)))
          have hys4_73 : List.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
              cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
              (fun _ : ℕ => True) [(p5, e5), (p6, e6), (p7, e7), (p8, e8)] 73 :=
            ⟨hge73, hp5_gt2, hp5, hp5_odd, he5, hys3_fold⟩
          exact h7sq_73 [x1, x2, x3, x4] [(p5, e5), (p6, e6), (p7, e7), (p8, e8)] ⟨hxs', hys4_73, rfl⟩ hpc hsize hweird hprim
        · by_cases he2_eq2 : x2.2 = 2
          · have hp5_le71 : p5 ≤ 71 := by
              have hne72 : p5 ≠ 72 := fun h => absurd (h ▸ hp5) (by decide)
              omega
            have hn_eq : n = 3 ^ 2 * 7 ^ 2 * 11 ^ x3.2 * 19 ^ x4.2 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
              dsimp only [n]
              simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1, he2_eq2]
              ring
            exact hweird.2 (main_factored hp5 (by omega) hp5_le71
              hsize hweird.1 hprim (by decide : 1 ≤ 2) hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
              (fun _ _ _ _ _ _ hnot19 _ =>
                False.elim (hnot19 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨3, by decide⟩ : 19 ∣ powSum 7 2) _) _) _) _) _) _))))
          · have he2_3 : 3 ≤ x2.2 := by omega
            have hp5_lt : p5 < 73 := by omega
            have hp5_or : p5 = 53 ∨ p5 = 59 ∨ p5 = 61 ∨ p5 = 67 ∨ p5 = 71 := by
              interval_cases p5 <;> first | exact absurd hp5 (by decide) | decide
            rcases hp5_or with rfl | rfl | rfl | rfl | rfl
            ·
              have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 53 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
                dsimp only [n]
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
                ring
              by_cases he2_big : 13 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 13 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
                have h5 : 53 ≤ 53 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 53
                have h6 : 55 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 57 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 59 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have hbig : 3 ^ 2 * 7 ^ 13 * 11 * 19 * 53 * 55 * 57 * 59 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored (p5 := 53) (by decide) (by decide) (by decide)
                hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
                (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
                  check_all_g53_7cb hsize hp6 hp7 hp8 he2_3 hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
            ·
              have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 59 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
                dsimp only [n]
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
                ring
              by_cases he2_big : 13 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 13 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
                have h5 : 59 ≤ 59 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 59
                have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have hbig : 3 ^ 2 * 7 ^ 13 * 11 * 19 * 59 * 61 * 63 * 65 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored (p5 := 59) (by decide) (by decide) (by decide)
                hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
                (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
                  check_all_g59_7cb hsize hp6 hp7 hp8 he2_3 hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
            · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
                  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
                  [(3, 2, true), (7, 2, false), (11, 1, false), (19, 1, false), (61, 1, false)]
                  [x1, x2, x3, x4, (61, e5)] :=
                List.Forall₂.cons hx1_p (List.Forall₂.cons ⟨hx2pr, hx2p, he2_2, fun h => by cases h⟩
                  (List.Forall₂.cons hx3_p (List.Forall₂.cons hx4_p
                    (List.Forall₂.cons ⟨hp5, rfl, he5, fun h => by cases h⟩ List.Forall₂.nil))))
              have happ : [x1, x2, x3, x4, (61, e5)] ++ [(p6, e6), (p7, e7), (p8, e8)] = [x1, x2, x3, x4] ++ ((61, e5) :: [(p6, e6), (p7, e7), (p8, e8)]) := by simp
              exact h7sq_61 [x1, x2, x3, x4, (61, e5)] [(p6, e6), (p7, e7), (p8, e8)] ⟨hxs', hys3_fold, rfl⟩
                (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
            ·
              have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
                dsimp only [n]
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
                ring
              by_cases he2_big : 13 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 13 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
                have h5 : 67 ≤ 67 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 67
                have h6 : 69 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 71 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 73 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have hbig : 3 ^ 2 * 7 ^ 13 * 11 * 19 * 67 * 69 * 71 * 73 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored (p5 := 67) (by decide) (by decide) (by decide)
                hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
                (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
                  check_all_g67_7cb hsize hp6 hp7 hp8 he2_3 hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
            ·
              have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 71 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
                dsimp only [n]
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
                ring
              by_cases he2_big : 13 ≤ x2.2
              · exfalso
                have h2 : 7 ^ 13 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
                have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
                have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
                have h5 : 71 ≤ 71 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 71
                have h6 : 73 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
                have h7 : 75 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
                have h8 : 77 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
                have hbig : 3 ^ 2 * 7 ^ 13 * 11 * 19 * 71 * 73 * 75 * 77 ≤ n := by
                  rw [hn_eq]
                  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
                exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
              exact hweird.2 (main_factored (p5 := 71) (by decide) (by decide) (by decide)
                hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
                (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
                  check_all_g71_7cb hsize hp6 hp7 hp8 he2_3 hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
    · have hp5_lt : p5 < 53 := by omega
      have hp5_or : p5 = 37 ∨ p5 = 41 ∨ p5 = 43 ∨ p5 = 47 := by
        interval_cases p5 <;> first | exact absurd hp5 (by decide) | decide
      rcases hp5_or with rfl | rfl | rfl | rfl
      ·
        have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          dsimp only [n]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
          ring
        by_cases he2_big : 14 ≤ x2.2
        · exfalso
          have h2 : 7 ^ 14 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
          have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
          have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
          have h5 : 37 ≤ 37 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 37
          have h6 : 39 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
          have h7 : 41 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
          have h8 : 43 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
          have hbig : 3 ^ 2 * 7 ^ 14 * 11 * 19 * 37 * 39 * 41 * 43 ≤ n := by
            rw [hn_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
          exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
        exact hweird.2 (main_factored (p5 := 37) (by decide) (by decide) (by decide)
          hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
          (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
            check_all_g37 hsize hp6 hp7 hp8 hx2_le hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
      · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3, 2, true), (7, 1, false), (11, 1, false), (19, 1, false), (41, 1, false)]
            [x1, x2, x3, x4, (41, e5)] :=
          List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p (List.Forall₂.cons hx4_p
            (List.Forall₂.cons ⟨hp5, rfl, he5, fun h => by cases h⟩ List.Forall₂.nil))))
        have happ : [x1, x2, x3, x4, (41, e5)] ++ [(p6, e6), (p7, e7), (p8, e8)] = [x1, x2, x3, x4] ++ ((41, e5) :: [(p6, e6), (p7, e7), (p8, e8)]) := by simp
        exact h41 [x1, x2, x3, x4, (41, e5)] [(p6, e6), (p7, e7), (p8, e8)] ⟨hxs', hys3_fold, rfl⟩
          (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
      ·
        have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x4.2 * 43 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          dsimp only [n]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1]
          ring
        by_cases he2_big : 14 ≤ x2.2
        · exfalso
          have h2 : 7 ^ 14 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
          have h3 : 11 ≤ 11 ^ x3.2 := Nat.le_self_pow (Nat.ne_of_gt hx3_le) 11
          have h4 : 19 ≤ 19 ^ x4.2 := Nat.le_self_pow (Nat.ne_of_gt hx4_le) 19
          have h5 : 43 ≤ 43 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 43
          have h6 : 45 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
          have h7 : 47 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
          have h8 : 49 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
          have hbig : 3 ^ 2 * 7 ^ 14 * 11 * 19 * 43 * 45 * 47 * 49 ≤ n := by
            rw [hn_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul le_rfl h2) h3) h4) h5) h6) h7) h8
          exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
        exact hweird.2 (main_factored (p5 := 43) (by decide) (by decide) (by decide)
          hsize hweird.1 hprim hx2_le hx3_le hx4_le he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
          (fun hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5 =>
            check_all_g43 hsize hp6 hp7 hp8 hx2_le hx3_le hx4_le he5 he2_big hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw h7 h11 h19 h5))
      · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3, 2, true), (7, 1, false), (11, 1, false), (19, 1, false), (47, 1, false)]
            [x1, x2, x3, x4, (47, e5)] :=
          List.Forall₂.cons hx1_p (List.Forall₂.cons hx2_p (List.Forall₂.cons hx3_p (List.Forall₂.cons hx4_p
            (List.Forall₂.cons ⟨hp5, rfl, he5, fun h => by cases h⟩ List.Forall₂.nil))))
        have happ : [x1, x2, x3, x4, (47, e5)] ++ [(p6, e6), (p7, e7), (p8, e8)] = [x1, x2, x3, x4] ++ ((47, e5) :: [(p6, e6), (p7, e7), (p8, e8)]) := by simp
        exact h47 [x1, x2, x3, x4, (47, e5)] [(p6, e6), (p7, e7), (p8, e8)] ⟨hxs', hys3_fold, rfl⟩
          (by rwa [happ]) (by simpa [n, happ] using hsize) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hprim)
  · simp at hys_len

end OMA.OddWeirdBox_3_693_19_41c

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.OddWeirdBox_3_693_19_41c.main
