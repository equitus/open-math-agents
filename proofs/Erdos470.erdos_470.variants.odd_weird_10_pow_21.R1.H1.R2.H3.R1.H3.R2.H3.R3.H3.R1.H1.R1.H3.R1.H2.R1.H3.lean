import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R1.H3.R1.H2.R1.H3`

Proves `closes [(3, 1, true), (7, 1, false), (11, 1, false), (13, 4, false), (19, 1, false)] 25 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `3003 = 3 * 7 * 11 * 13`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`,
   `step = 2`, `U = 2342`, `77 * 3003 ≤ 100 * 2342`), lifted across `7^(e2-1)`, `11^(e3-1)`, `13^(e4-1)` via
   `ModCover(3003, 7/11/13)`, and unconditionally across `19^ea`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {2, 6, 26, 30}` checker:** Across the 99 surviving exponent tuples
   (with `7, 11, 19 ∤ s`, parity ruling out `5, 9`), proving `4 * p8 < w7` (`3 * p8 + 30 ≤ U7`) and
   eliminating all even `E ∈ BAD39039`.
-/

namespace OMA.OddWeirdBox3003_13p4_19_r3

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

/- ## Section 3: `CovBad` base `39039 = 3 * 7 * 11 * 13^2` (`BAD39039 = [2, 5, 6, 9, 26, 30]`, `step = 2`) -/

def BAD39039 : List ℕ := [2, 5, 6, 9, 26, 30]

lemma ok_props_bad39039 : checkBadProps BAD39039 30 2 = true := by decide
lemma bad_le_39039 : ∀ b ∈ BAD39039, b ≤ 30 := (checkBadProps_sound ok_props_bad39039).1
lemma bad_run_39039 : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BAD39039 := (checkBadProps_sound ok_props_bad39039).2

lemma ok_cov_3003 :
    checkCovBad BAD39039 30 3003 174 [1, 3, 7, 11, 13, 21, 33, 39, 77] [91, 143, 231, 273, 429, 1001] = true := by
  decide +kernel

lemma covBad_base_3003 : CovBad BAD39039 3003 2342 := by
  have h := covBad_of_check ok_cov_3003
  have hu : 174 + ([91, 143, 231, 273, 429, 1001] : List ℕ).sum = 2342 := by decide
  rwa [hu] at h

lemma ok_mod_3003_7 : checkModCover 3003 7 28 [1, 3, 11, 13] = true := by decide +kernel
lemma ok_mod_3003_11 : checkModCover 3003 11 24 [1, 3, 7, 13] = true := by decide +kernel
lemma ok_mod_3003_13 : checkModCover 3003 13 22 [1, 3, 7, 11] = true := by decide +kernel

lemma covBad_lift_3003 (e2 e3 e4 : ℕ) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4)
      (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 2342) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 3003)
    covBad_base_3003 bad_le_39039 ok_mod_3003_7 (by decide : 7 * (30 + 1) + 28 ≤ 2342 + 1) (e2 - 1)
  have hm1_pos : 0 < 3003 * 7 ^ (e2 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 2342 ≤ 7 ^ (e2 - 1) * 2342 := Nat.le_mul_of_pos_left 2342 (pow_pos (by decide) _)
  have hp11 := checkModCover_sound ok_mod_3003_11
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 11) hm1_pos h1 bad_le_39039
    (fun b hb => ⟨dvd_mul_of_dvd_left (hp11.1 b hb).1 _, (hp11.1 b hb).2⟩) hp11.2 (by omega) (e3 - 1)
  have hm2_pos : 0 < 3003 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hU2_ge : 2342 ≤ 11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 2342) :=
    le_trans hU1_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hp13 := checkModCover_sound ok_mod_3003_13
  have h3 := covBad_lift_same_prime_pow (by decide : Nat.Prime 13) hm2_pos h2 bad_le_39039
    (fun b hb => ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp13.1 b hb).1 _) _, (hp13.1 b hb).2⟩)
    hp13.2 (by omega) (e4 - 1)
  have hm : 3003 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 := by
    have h7 : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    have h11 : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have h13 : 13 ^ 1 * 13 ^ (e4 - 1) = 13 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
    calc 3003 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1)
        = 3 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * (13 ^ 1 * 13 ^ (e4 - 1)) := by ring
      _ = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 := by rw [h7, h11, h13]
  have hU : 13 ^ (e4 - 1) * (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 2342)) =
      7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 2342 := by ring
  rwa [hm, hU] at h3

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 8` and `E ∉ {6, 30}` (`7, 11, 13, 19, 23 ∤ s`) -/

def hasSmallFactor23 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0

def hasKill39039 (s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 19) 0

def checkE8Pow (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      hasKill39039 s8p ||
        (!Nat.beq (s7 * s8p - 2 * w7 * pe8) 2 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 6 &&
         !Nat.beq (s7 * s8p - 2 * w7 * pe8) 26 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 30)
    else
      checkE8Pow w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      hasKill39039 (q + 1)

def checkW7 (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 7 then false
    else
      let ok1 := checkE8One w7 s7 p7 d7 2 && checkE8One w7 s7 p7 d7 6 &&
        checkE8One w7 s7 p7 d7 26 && checkE8One w7 s7 p7 d7 30
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let okCur :=
        if hasKill39039 s7p then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 p7 w7 s7
      okCur && checkP7Pow w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
     hasSmallFactor23 p7 then true
  else checkP7Pow w6 s6 p7 7 p7 (p7 + 1)

def checkB7Loop (w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let a := p6 + 2
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble a b then b else a
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop w6 s6 lo7 ub7 15 b7_0

def checkP6Pow (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let okCur :=
        if hasKill39039 s6p then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 w6 s6 p6
      okCur && checkP6Pow w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
     hasSmallFactor23 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow w5 s5 p6 8 p6 (p6 + 1)

def checkBoxB6 (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness of the checker -/

lemma hasSmallFactor23_false_of_prime {p : ℕ} (hp : p.Prime) (hp23 : 23 < p) :
    hasSmallFactor23 p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [hasSmallFactor23,
    beq_false (nd 11 (by decide) (by omega)), beq_false (nd 13 (by decide) (by omega)),
    beq_false (nd 17 (by decide) (by omega)), beq_false (nd 19 (by decide) (by omega)),
    beq_false (nd 23 (by decide) (by omega)), Bool.false_or]

lemma hasKill39039_false {s : ℕ}
    (h7 : s % 7 ≠ 0) (h11 : s % 11 ≠ 0) (hpa : s % 19 ≠ 0) :
    hasKill39039 s = false := by
  simp only [hasKill39039, beq_false h7, beq_false h11, beq_false hpa, Bool.false_or]

lemma checkW7_d7_ge8 {p7 w7 s7 : ℕ} (hdef : s7 < 2 * w7) (hchk : checkW7 p7 w7 s7 = true) :
    8 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hble : Nat.ble (2 * w7 - s7) 7 = true := Nat.ble_eq.mpr (by omega)
  rw [hble] at hchk; exact Bool.false_ne_true hchk

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_gt7 : 7 < p8) (hE_pos : 0 < E) (hsE : E < s7)
    (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (hkill : hasKill39039 (p8 + 1) = false)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E = true)
    (hE : s7 * (p8 + 1) - 2 * (w7 * p8) = E) : False := by
  set d7 := 2 * w7 - s7
  have hd_pos : 0 < d7 := by omega
  have hd_eq : d7 * p8 = s7 - E := by
    have : s7 + d7 = 2 * w7 := by omega
    have h1 : 2 * (w7 * p8) = s7 * p8 + d7 * p8 := by
      calc 2 * (w7 * p8) = (2 * w7) * p8 := by ring
        _ = (s7 + d7) * p8 := by rw [this]
        _ = s7 * p8 + d7 * p8 := by ring
    have h2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hd_eq, mul_comm]; exact Nat.mul_mod_left p8 d7
  have hq : (s7 - E) / d7 = p8 := by rw [← hd_eq]; exact Nat.mul_div_right p8 hd_pos
  simp only [checkE8One] at hchk
  have hc : (Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0) = false := by
    simp [ble_false hsE, hmod]
  rw [hc] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, hq] at hchk
  have hns := prime_not_dvd_small hp8 hp8_gt7
  have hbad : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8) || Nat.beq (p8 % 2) 0 ||
      Nat.beq (p8 % 3) 0 || Nat.beq (p8 % 5) 0 || Nat.beq (p8 % 7) 0 ||
      hasKill39039 (p8 + 1)) = false := by
    simp [ble_false hp78, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
      beq_false hns.2.2.1, beq_false hns.2.2.2, hkill]
  rw [hbad] at hchk; exact Bool.false_ne_true hchk

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    hasKill39039 (powSum q e8) = false →
    (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨
     s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 26 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 30) → False
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hprev, hkill, hE => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte, hkill, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul] at h
      rcases hE with h2 | h6 | h26 | h30
      · rw [h2] at h; exact Bool.false_ne_true h.1.1.1.symm
      · rw [h6] at h; exact Bool.false_ne_true h.1.1.2.symm
      · rw [h26] at h; exact Bool.false_ne_true h.1.2.symm
      · rw [h30] at h; exact Bool.false_ne_true h.2.symm
    · have hdef_k := hprev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hprev hkill hE

lemma checkW7_elim_sound {p7 w7 s7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_gt7 : 7 < p8) (he8 : 1 ≤ e8) (hs7_30 : 30 < s7)
    (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hprev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (hkill : hasKill39039 (powSum p8 e8) = false)
    (hchk : checkW7 p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨
     s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 26 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 30) : False := by
  have hd_ge8 : 8 ≤ 2 * w7 - s7 := checkW7_d7_ge8 hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 7 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd_pos : 0 < d7 := by omega
  by_cases he1 : e8 = 1
  · subst he1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hkill hE
    rw [pow_one] at hlim hE
    rcases hE with h2 | h6 | h26 | h30
    · exact checkE8One_sound hp8 hp78 hp8_gt7 (by omega) (by omega) hdef7 hlim hkill hchk.1.1.1.1 h2
    · exact checkE8One_sound hp8 hp78 hp8_gt7 (by omega) (by omega) hdef7 hlim hkill hchk.1.1.1.2 h6
    · exact checkE8One_sound hp8 hp78 hp8_gt7 (by omega) (by omega) hdef7 hlim hkill hchk.1.1.2 h26
    · exact checkE8One_sound hp8 hp78 hp8_gt7 (by omega) (by omega) hdef7 hlim hkill hchk.1.2 h30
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
    have hstart : checkE8Pow w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE8Pow_sound 5 hp8.pos hstart e8 he2 hlim hab hprev hkill hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkP7Pow w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    hasKill39039 (powSum p7 e7) = false →
    checkW7 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7, hke, hlim, hdef, hkill => by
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
    · have hnext : checkP7Pow w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hnext e7 (by omega) hlim hdef hkill

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT → checkP7 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_gt7, hlo, hub, hb7, hlim => by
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

lemma checkW6_sound {w6 s6 p6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp7_23 : 23 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hkill7 : hasKill39039 (powSum p7 e7) = false)
    (hchk : checkW6 w6 s6 p6 = true) :
    checkW7 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  simp only [checkW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d6 := 2 * w6 - s6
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
  have hp7_chk := checkB7Loop_sound 15 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor23 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor23_false_of_prime hp7 hp7_23]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 7 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 7 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    hasKill39039 (powSum p6 e6) = false →
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hdef, hkill => by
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
    · have hnext : checkP6Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hnext e6 (by omega) hlim hdef hkill

lemma checkP6_sound {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_23 : 23 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hkill6 : hasKill39039 (powSum p6 e6) = false)
    (hchk : checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
  have hp68 : p6 + 4 ≤ p8 := by omega
  have hlim6e : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT := by
    have h1 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (n := e7) (by omega) p7)
    have h2 : p6 + 4 ≤ p8 ^ e8 := le_trans hp68 (Nat.le_self_pow (n := e8) (by omega) p8)
    have h3' : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) ≤ w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    exact lt_of_le_of_lt h3' hlim
  have hlim6 : w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
      (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)))) hlim6e
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 hp68 hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  simp only [checkP6] at hchk
  have hf1 : (Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
      hasSmallFactor23 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor23_false_of_prime hp6 hp6_23]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow w5 s5 p6 8 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 8 hp6.pos hstart e6 he6 hlim6e hdef6 hkill6

lemma p6_ub_of_ab3 {w5 s5 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hs5_lt : s5 < 2 * w5) (hp6_ge : 3 ≤ p6) (hub_ok : (3 * s5) / (2 * w5 - s5) + 1 ≤ ub6)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :
    p6 ≤ ub6 := by
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 (by omega) hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  exact le_trans (le_div_add_one_of_mul_lt (by omega) (d_bound_tail3 hs5_lt (by omega) hab3)) hub_ok

lemma get_checkW7_case {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 23 < lo6)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7 : ¬ 7 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot11 : ¬ 11 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot19 : ¬ 19 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `39039_13p4_19_r3` -/

theorem ok_t1_1_4_1_0 : checkBoxB6 125354229 237626880 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 125354229 237626880 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_1_0 _ hr

theorem ok_t1_1_4_2_0 : checkBoxB6 2381730351 4526792064 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 2381730351 4526792064 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_2_0 _ hr

theorem ok_t1_1_4_3_0 : checkBoxB6 45252876669 86020930560 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 45252876669 86020930560 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_3_0 _ hr

theorem ok_t1_1_4_4_0 : checkBoxB6 859804656711 1634409561984 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 859804656711 1634409561984 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_4_0 _ hr

theorem ok_t1_1_4_6_0 : checkBoxB6 310389481072671 590022089503104 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 310389481072671 590022089503104 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_6_0 _ hr

theorem ok_t1_1_4_7_0 : checkBoxB6 5897400140380749 11210419712440320 25 53 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_7_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 53) :
    checkP6 5897400140380749 11210419712440320 25 53 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_7_0 _ hr

theorem ok_t1_1_6_1_0 : checkBoxB6 21184864701 40159050240 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 21184864701 40159050240 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_1_0 _ hr

theorem ok_t1_1_6_2_0 : checkBoxB6 402512429319 765029907072 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 402512429319 765029907072 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_2_0 _ hr

theorem ok_t1_1_6_3_0 : checkBoxB6 7647736157061 14537576186880 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 7647736157061 14537576186880 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_3_0 _ hr

theorem ok_t1_1_6_4_0 : checkBoxB6 145306986984159 276215955503232 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 145306986984159 276215955503232 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_4_0 _ hr

theorem ok_t1_1_8_1_0 : checkBoxB6 3580242134469 6786879598080 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_8_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 3580242134469 6786879598080 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_8_1_0 _ hr

theorem ok_t1_1_8_2_0 : checkBoxB6 68024600554911 129290056343424 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_8_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 68024600554911 129290056343424 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_8_2_0 _ hr

theorem ok_t1_1_8_3_0 : checkBoxB6 1292467410543309 2456850414504960 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_8_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 1292467410543309 2456850414504960 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_8_3_0 _ hr

theorem ok_t1_1_8_4_0 : checkBoxB6 24556880800322871 46680497219574144 25 32 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_8_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 32) :
    checkP6 24556880800322871 46680497219574144 25 32 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_8_4_0 _ hr

theorem ok_t1_1_10_1_0 : checkBoxB6 605060920725261 1146982652183040 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_10_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 605060920725261 1146982652183040 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_10_1_0 _ hr

theorem ok_t1_1_10_2_0 : checkBoxB6 11496157493779959 21850019524086912 25 42 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_10_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 42) :
    checkP6 11496157493779959 21850019524086912 25 42 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_10_2_0 _ hr

theorem ok_t1_3_4_1_0 : checkBoxB6 15167861709 28990479360 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 15167861709 28990479360 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_1_0 _ hr

theorem ok_t1_3_4_2_0 : checkBoxB6 288189372471 552268631808 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 288189372471 552268631808 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_2_0 _ hr

theorem ok_t1_3_4_3_0 : checkBoxB6 5475598076949 10494553528320 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 5475598076949 10494553528320 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_3_0 _ hr

theorem ok_t1_3_4_4_0 : checkBoxB6 104036363462031 199397966562048 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 104036363462031 199397966562048 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_4_0 _ hr

theorem ok_t1_3_4_6_0 : checkBoxB6 37557127209793191 71982694919378688 25 27 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 27) :
    checkP6 37557127209793191 71982694919378688 25 27 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_6_0 _ hr

theorem ok_t1_3_6_1_0 : checkBoxB6 2563368628821 4899404129280 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 2563368628821 4899404129280 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_6_1_0 _ hr

theorem ok_t1_3_6_2_0 : checkBoxB6 48704003947599 93333648662784 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 48704003947599 93333648662784 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_6_2_0 _ hr

theorem ok_t1_3_6_3_0 : checkBoxB6 925376075004381 1773584294799360 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 925376075004381 1773584294799360 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_6_3_0 _ hr

theorem ok_t1_3_6_4_0 : checkBoxB6 17582145425083239 33698346571394304 25 36 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_6_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 36) :
    checkP6 17582145425083239 33698346571394304 25 36 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_6_4_0 _ hr

theorem ok_t1_3_8_1_0 : checkBoxB6 433209298270749 827999310965760 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_8_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 433209298270749 827999310965760 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_8_1_0 _ hr

theorem ok_t1_3_8_2_0 : checkBoxB6 8230976667144231 15773386873897728 25 47 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_8_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 47) :
    checkP6 8230976667144231 15773386873897728 25 47 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_8_2_0 _ hr

theorem ok_t1_4_4_1_0 : checkBoxB6 166846478799 318915075200 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 166846478799 318915075200 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_1_0 _ hr

theorem ok_t1_4_4_2_0 : checkBoxB6 3170083097181 6075332182560 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 3170083097181 6075332182560 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_2_0 _ hr

theorem ok_t1_4_4_3_0 : checkBoxB6 60231578846439 115447257222400 25 70 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 70) :
    checkP6 60231578846439 115447257222400 25 70 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_3_0 _ hr

theorem ok_t1_4_4_4_0 : checkBoxB6 1144399998082341 2193513832979360 25 70 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 70) :
    checkP6 1144399998082341 2193513832979360 25 70 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_4_0 _ hr

theorem ok_t1_4_6_1_0 : checkBoxB6 28197054917031 53896792009600 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 28197054917031 53896792009600 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_6_1_0 _ hr

theorem ok_t1_4_6_2_0 : checkBoxB6 535744043423589 1026733887782880 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 535744043423589 1026733887782880 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_6_2_0 _ hr

theorem ok_t1_4_6_3_0 : checkBoxB6 10179136825048191 19510638707475200 25 44 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 44) :
    checkP6 10179136825048191 19510638707475200 25 44 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_6_3_0 _ hr

theorem ok_t1_4_8_1_0 : checkBoxB6 4765302280978239 9108557993923200 25 57 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_8_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 57) :
    checkP6 4765302280978239 9108557993923200 25 57 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_8_1_0 _ hr

theorem ok_t1_6_4_1_0 : checkBoxB6 20188423934679 38588961726080 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 20188423934679 38588961726080 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_4_1_0 _ hr

theorem ok_t1_6_4_2_0 : checkBoxB6 383580054758901 735119720881824 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 383580054758901 735119720881824 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_4_2_0 _ hr

theorem ok_t1_6_4_3_0 : checkBoxB6 7288021040419119 13969204144840960 25 49 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 49) :
    checkP6 7288021040419119 13969204144840960 25 49 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_4_3_0 _ hr

theorem ok_t1_6_6_1_0 : checkBoxB6 3411843644960751 6521551992211840 25 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 3411843644960751 6521551992211840 25 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_6_1_0 _ hr

theorem ok_t1_7_4_1_0 : checkBoxB6 222072663281469 424478598789120 25 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 222072663281469 424478598789120 25 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_4_1_0 _ hr

theorem ok_t1_7_4_2_0 : checkBoxB6 4219380602347911 8086317306932736 25 59 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 59) :
    checkP6 4219380602347911 8086317306932736 25 59 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_4_2_0 _ hr

theorem ok_t1_7_6_1_0 : checkBoxB6 37530280094568261 71737075260917760 25 27 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 27) :
    checkP6 37530280094568261 71737075260917760 25 27 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_6_1_0 _ hr

theorem ok_t1_9_4_1_0 : checkBoxB6 26870792257057749 51361910691110400 25 31 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_9_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 31) :
    checkP6 26870792257057749 51361910691110400 25 31 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_9_4_1_0 _ hr

theorem ok_t3_1_4_1_0 : checkBoxB6 6142357221 11881344000 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 6142357221 11881344000 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_1_0 _ hr

theorem ok_t3_1_4_2_0 : checkBoxB6 116704787199 226339603200 33 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 116704787199 226339603200 33 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_2_0 _ hr

theorem ok_t3_1_4_3_0 : checkBoxB6 2217390956781 4301046528000 33 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 2217390956781 4301046528000 33 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_3_0 _ hr

theorem ok_t3_1_4_4_0 : checkBoxB6 42130428178839 81720478099200 33 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 42130428178839 81720478099200 33 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_4_0 _ hr

theorem ok_t3_1_4_6_0 : checkBoxB6 15209084572560879 29501104475155200 33 38 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 38) :
    checkP6 15209084572560879 29501104475155200 33 38 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_6_0 _ hr

theorem ok_t3_1_6_1_0 : checkBoxB6 1038058370349 2007952512000 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 1038058370349 2007952512000 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_1_0 _ hr

theorem ok_t3_1_6_2_0 : checkBoxB6 19723109036631 38251495353600 33 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 19723109036631 38251495353600 33 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_2_0 _ hr

theorem ok_t3_1_6_3_0 : checkBoxB6 374739071695989 726878809344000 33 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 374739071695989 726878809344000 33 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_3_0 _ hr

theorem ok_t3_1_6_4_0 : checkBoxB6 7120042362223791 13810797775161600 33 50 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 50) :
    checkP6 7120042362223791 13810797775161600 33 50 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_4_0 _ hr

theorem ok_t3_1_8_1_0 : checkBoxB6 175431864588981 339343979904000 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_8_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 175431864588981 339343979904000 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_8_1_0 _ hr

theorem ok_t3_1_8_2_0 : checkBoxB6 3333205427190639 6464502817171200 33 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_8_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 3333205427190639 6464502817171200 33 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_8_2_0 _ hr

theorem ok_t3_1_10_1_0 : checkBoxB6 29647985115537789 57349132609152000 30 30 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_10_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 30) :
    checkP6 29647985115537789 57349132609152000 30 30 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_10_1_0 _ hr

theorem ok_t3_3_4_1_0 : checkBoxB6 743225223741 1449523968000 40 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 743225223741 1449523968000 40 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_1_0 _ hr

theorem ok_t3_3_4_2_0 : checkBoxB6 14121279251079 27613431590400 44 132 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 44 ≤ p6) (hub : p6 ≤ 132) :
    checkP6 14121279251079 27613431590400 44 132 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_2_0 _ hr

theorem ok_t3_3_4_3_0 : checkBoxB6 268304305770501 524727676416000 45 133 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 133) :
    checkP6 268304305770501 524727676416000 45 133 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_3_0 _ hr

theorem ok_t3_3_4_4_0 : checkBoxB6 5097781809639519 9969898328102400 45 56 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 56) :
    checkP6 5097781809639519 9969898328102400 45 56 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_4_0 _ hr

theorem ok_t3_3_6_1_0 : checkBoxB6 125605062812229 244970206464000 40 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 125605062812229 244970206464000 40 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_6_1_0 _ hr

theorem ok_t3_3_6_2_0 : checkBoxB6 2386496193432351 4666682433139200 44 72 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 44 ≤ p6) (hub : p6 ≤ 72) :
    checkP6 2386496193432351 4666682433139200 44 72 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_6_2_0 _ hr

theorem ok_t3_4_4_1_0 : checkBoxB6 8175477461151 15945753760000 40 119 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 119) :
    checkP6 8175477461151 15945753760000 40 119 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_4_1_0 _ hr

theorem ok_t3_4_4_2_0 : checkBoxB6 155334071761869 303766609128000 45 133 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 133) :
    checkP6 155334071761869 303766609128000 45 133 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_4_2_0 _ hr

theorem ok_t3_4_4_3_0 : checkBoxB6 2951347363475511 5772362861120000 45 67 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 67) :
    checkP6 2951347363475511 5772362861120000 45 67 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_4_3_0 _ hr

theorem ok_t3_4_6_1_0 : checkBoxB6 1381655690934519 2694839600480000 40 87 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 87) :
    checkP6 1381655690934519 2694839600480000 40 87 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_6_1_0 _ hr

theorem ok_t3_6_4_1_0 : checkBoxB6 989232772799271 1929448086304000 40 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 989232772799271 1929448086304000 40 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_4_1_0 _ hr

theorem ok_t3_7_4_1_0 : checkBoxB6 10881560500791981 21223929939456000 40 43 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_7_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 43) :
    checkP6 10881560500791981 21223929939456000 40 43 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_7_4_1_0 _ hr

theorem ok_t4_1_4_1_0 : checkBoxB6 42996500547 83199111360 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 42996500547 83199111360 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_1_0 _ hr

theorem ok_t4_1_4_2_0 : checkBoxB6 816933510393 1584943071408 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 816933510393 1584943071408 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_2_0 _ hr

theorem ok_t4_1_4_3_0 : checkBoxB6 15521736697467 30118078312320 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 15521736697467 30118078312320 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_3_0 _ hr

theorem ok_t4_1_4_4_0 : checkBoxB6 294912997251873 572247647889648 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 294912997251873 572247647889648 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_4_0 _ hr

theorem ok_t4_1_6_1_0 : checkBoxB6 7266408592443 14060687465280 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 7266408592443 14060687465280 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_1_0 _ hr

theorem ok_t4_1_6_2_0 : checkBoxB6 138061763256417 267856096213584 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 138061763256417 267856096213584 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_2_0 _ hr

theorem ok_t4_1_6_3_0 : checkBoxB6 2623173501871923 5089968862431360 33 70 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 70) :
    checkP6 2623173501871923 5089968862431360 33 70 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_3_0 _ hr

theorem ok_t4_1_8_1_0 : checkBoxB6 1228023052122867 2376256219277760 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_8_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 1228023052122867 2376256219277760 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_8_1_0 _ hr

theorem ok_t4_1_8_2_0 : checkBoxB6 23332437990334473 45267680977241328 33 33 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_8_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 33) :
    checkP6 23332437990334473 45267680977241328 33 33 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_8_2_0 _ hr

theorem ok_t4_3_4_1_0 : checkBoxB6 5202576566187 10150291585920 40 120 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 120) :
    checkP6 5202576566187 10150291585920 40 120 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_4_1_0 _ hr

theorem ok_t4_3_4_2_0 : checkBoxB6 98848954757553 193363054711776 45 134 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 134) :
    checkP6 98848954757553 193363054711776 45 134 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_4_2_0 _ hr

theorem ok_t4_3_4_3_0 : checkBoxB6 1878130140393507 3674405554103040 45 79 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 79) :
    checkP6 1878130140393507 3674405554103040 45 79 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_4_3_0 _ hr

theorem ok_t4_3_6_1_0 : checkBoxB6 879235439685603 1715403870764160 40 102 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 102) :
    checkP6 879235439685603 1715403870764160 40 102 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_6_1_0 _ hr

theorem ok_t4_4_4_1_0 : checkBoxB6 57228342228057 111660140704400 40 120 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 120) :
    checkP6 57228342228057 111660140704400 40 120 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_4_1_0 _ hr

theorem ok_t4_4_4_2_0 : checkBoxB6 1087338502333083 2127125680418820 45 95 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 95) :
    checkP6 1087338502333083 2127125680418820 45 95 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_4_2_0 _ hr

theorem ok_t4_4_6_1_0 : checkBoxB6 9671589836541633 18870614302361200 40 44 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 44) :
    checkP6 9671589836541633 18870614302361200 40 44 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_6_1_0 _ hr

theorem ok_t4_6_4_1_0 : checkBoxB6 6924629409594897 13510960224343760 40 50 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 50) :
    checkP6 6924629409594897 13510960224343760 40 50 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_4_1_0 _ hr

theorem ok_t6_1_4_1_0 : checkBoxB6 2106828526803 4076994083520 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 2106828526803 4076994083520 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_1_0 _ hr

theorem ok_t6_1_4_2_0 : checkBoxB6 40029742009257 77666737291056 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 40029742009257 77666737291056 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_2_0 _ hr

theorem ok_t6_1_4_3_0 : checkBoxB6 760565098175883 1475871858234240 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 760565098175883 1475871858234240 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_3_0 _ hr

theorem ok_t6_1_4_4_0 : checkBoxB6 14450736865341777 28041769156154736 33 39 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 39) :
    checkP6 14450736865341777 28041769156154736 33 39 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_4_0 _ hr

theorem ok_t6_1_6_1_0 : checkBoxB6 356054021029707 689013844848960 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 356054021029707 689013844848960 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_6_1_0 _ hr

theorem ok_t6_1_6_2_0 : checkBoxB6 6765026399564433 13125713744372688 33 50 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 50) :
    checkP6 6765026399564433 13125713744372688 33 50 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_6_2_0 _ hr

theorem ok_t6_3_4_1_0 : checkBoxB6 254926251743163 497393278189440 40 120 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 120) :
    checkP6 254926251743163 497393278189440 40 120 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_4_1_0 _ hr

theorem ok_t6_3_4_2_0 : checkBoxB6 4843598783120097 9475341949508832 45 57 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 45 ≤ p6) (hub : p6 ≤ 57) :
    checkP6 4843598783120097 9475341949508832 45 57 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_4_2_0 _ hr

theorem ok_t6_4_4_1_0 : checkBoxB6 2804188769174793 5471665809590800 41 68 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 41 ≤ p6) (hub : p6 ≤ 68) :
    checkP6 2804188769174793 5471665809590800 41 68 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_4_1_0 _ hr

theorem ok_t7_1_4_1_0 : checkBoxB6 14747799687621 28538988288000 30 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 14747799687621 28538988288000 30 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_4_1_0 _ hr

theorem ok_t7_1_4_2_0 : checkBoxB6 280208194064799 543667726886400 33 98 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 98) :
    checkP6 280208194064799 543667726886400 33 98 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_4_2_0 _ hr

theorem ok_t7_1_4_3_0 : checkBoxB6 5323955687231181 10331113760256000 33 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 33 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 5323955687231181 10331113760256000 33 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_4_3_0 _ hr

theorem ok_t7_1_6_1_0 : checkBoxB6 2492378147207949 4823101933824000 30 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2492378147207949 4823101933824000 30 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_6_1_0 _ hr

theorem ok_t7_3_4_1_0 : checkBoxB6 1784483762202141 3481756571136000 40 80 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 40 ≤ p6) (hub : p6 ≤ 80) :
    checkP6 1784483762202141 3481756571136000 40 80 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_4_1_0 _ hr

theorem ok_t10_1_4_1_0 : checkBoxB6 5058495292854003 9788874675875520 30 56 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 56) :
    checkP6 5058495292854003 9788874675875520 30 56 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_4_1_0 _ hr


lemma split_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 12 ≤ e2) (h2 : e2 ≠ 2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 := by
  have hlt : e2 < 12 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 10 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := by
  have hlt : e3 < 10 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_ea {ea : ℕ} (hlo : 1 ≤ ea) (hhi : ¬ 8 ≤ ea) (h5 : ea ≠ 5) :
    ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := by
  have hlt : ea < 8 := Nat.lt_of_not_le hhi
  interval_cases ea <;> first | exact absurd rfl h5 | decide

lemma split_e4 {e4 : ℕ} (hlo : 4 ≤ e4) (hhi : ¬ 12 ≤ e4) (h5 : e4 ≠ 5) (h7 : e4 ≠ 7) (h9 : e4 ≠ 9) (h11 : e4 ≠ 11) :
    e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10 := by
  have hlt : e4 < 12 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma check_p_1_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl
  · rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 125354229 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 237626880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 237626880 < 2 * 125354229) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 125354229) (s5 := 237626880) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 = 2381730351 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 2 = 4526792064 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4526792064 < 2 * 2381730351) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2381730351) (s5 := 4526792064) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 = 45252876669 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 3 = 86020930560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 86020930560 < 2 * 45252876669) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 45252876669) (s5 := 86020930560) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 = 859804656711 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 4 = 1634409561984 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1634409561984 < 2 * 859804656711) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 859804656711) (s5 := 1634409561984) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 = 310389481072671 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 6 = 590022089503104 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 590022089503104 < 2 * 310389481072671) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 310389481072671) (s5 := 590022089503104) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_6_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 19 ^ 7 = 5897400140380749 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 19 7 = 11210419712440320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 53 := by
        by_contra hgt
        have h6 : 54 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 56 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 58 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5897400140380749 * 54 * 56 * 58 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5897400140380749 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5897400140380749) (s5 := 11210419712440320) (lo6 := 25) (ub6 := 53)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_4_7_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 52455822301281399 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 52455822301281399 ≤ 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6 * 19 ^ ea := by
          rw [show 52455822301281399 = (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 = 21184864701 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 6 * powSum 19 1 = 40159050240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 40159050240 < 2 * 21184864701) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 21184864701) (s5 := 40159050240) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 = 402512429319 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 6 * powSum 19 2 = 765029907072 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 765029907072 < 2 * 402512429319) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 402512429319) (s5 := 765029907072) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 = 7647736157061 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 6 * powSum 19 3 = 14537576186880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 14537576186880 < 2 * 7647736157061) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 7647736157061) (s5 := 14537576186880) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_6_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 = 145306986984159 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 6 * powSum 19 4 = 276215955503232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 276215955503232 < 2 * 145306986984159) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 145306986984159) (s5 := 276215955503232) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_6_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8865033968916556431 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 8865033968916556431 ≤ 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8 * 19 ^ ea := by
          rw [show 8865033968916556431 = (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 = 3580242134469 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 8 * powSum 19 1 = 6786879598080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 6786879598080 < 2 * 3580242134469) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3580242134469) (s5 := 6786879598080) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_8_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 = 68024600554911 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 8 * powSum 19 2 = 129290056343424 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 129290056343424 < 2 * 68024600554911) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 68024600554911) (s5 := 129290056343424) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_8_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 = 1292467410543309 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 8 * powSum 19 3 = 2456850414504960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2456850414504960 < 2 * 1292467410543309) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1292467410543309) (s5 := 2456850414504960) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_8_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 8 * 19 ^ 4 = 24556880800322871 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 8 * powSum 19 4 = 46680497219574144 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 32 := by
        by_contra hgt
        have h6 : 33 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 35 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 37 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 24556880800322871 * 33 * 35 * 37 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24556880800322871 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 24556880800322871) (s5 := 46680497219574144) (lo6 := 25) (ub6 := 32)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_8_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 218426992381819221 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 218426992381819221 ≤ 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 10 * 19 ^ ea := by
          rw [show 218426992381819221 = (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 10) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 10 * 19 ^ 1 = 605060920725261 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 10 * powSum 19 1 = 1146982652183040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1146982652183040 < 2 * 605060920725261) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 605060920725261) (s5 := 1146982652183040) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_10_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 10 * 19 ^ 2 = 11496157493779959 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 10 * powSum 19 2 = 21850019524086912 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 42 := by
        by_contra hgt
        have h6 : 43 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 45 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 47 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 11496157493779959 * 43 * 45 * 47 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11496157493779959 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 11496157493779959) (s5 := 21850019524086912) (lo6 := 25) (ub6 := 42)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_1_10_2_p6 hp6 hlo hub)

lemma check_p_1_3 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 10 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 10 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 73212371407756581 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 73212371407756581 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea := by
        rw [show 73212371407756581 = (3 * 7 ^ 1 * 11 ^ 3) * 13 ^ 10 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl | rfl
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 19 ^ 7 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 713585416986070629 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 713585416986070629 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ ea := by
          rw [show 713585416986070629 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4) * 19 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 = 15167861709 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 19 1 = 28990479360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 28990479360 < 2 * 15167861709) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 15167861709) (s5 := 28990479360) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 = 288189372471 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 19 2 = 552268631808 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 552268631808 < 2 * 288189372471) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 288189372471) (s5 := 552268631808) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 = 5475598076949 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 19 3 = 10494553528320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 10494553528320 < 2 * 5475598076949) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 5475598076949) (s5 := 10494553528320) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 = 104036363462031 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 19 4 = 199397966562048 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 199397966562048 < 2 * 104036363462031) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 104036363462031) (s5 := 199397966562048) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_4_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 19 ^ 6 = 37557127209793191 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 19 6 = 71982694919378688 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 27 := by
        by_contra hgt
        have h6 : 28 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 30 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 32 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 37557127209793191 * 28 * 30 * 32 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 37557127209793191 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 37557127209793191) (s5 := 71982694919378688) (lo6 := 25) (ub6 := 27)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_4_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6347154498455049279 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 6347154498455049279 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6 * 19 ^ ea := by
          rw [show 6347154498455049279 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 = 2563368628821 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 6 * powSum 19 1 = 4899404129280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4899404129280 < 2 * 2563368628821) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2563368628821) (s5 := 4899404129280) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 = 48704003947599 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 6 * powSum 19 2 = 93333648662784 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 93333648662784 < 2 * 48704003947599) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 48704003947599) (s5 := 93333648662784) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 = 925376075004381 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 6 * powSum 19 3 = 1773584294799360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1773584294799360 < 2 * 925376075004381) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 925376075004381) (s5 := 1773584294799360) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_6_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 6 * 19 ^ 4 = 17582145425083239 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 6 * powSum 19 4 = 33698346571394304 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 36 := by
        by_contra hgt
        have h6 : 37 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 39 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 41 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 17582145425083239 * 37 * 39 * 41 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17582145425083239 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 17582145425083239) (s5 := 33698346571394304) (lo6 := 25) (ub6 := 36)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_6_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 156388556675740389 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 156388556675740389 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 8 * 19 ^ ea := by
          rw [show 156388556675740389 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 8) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 = 433209298270749 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 8 * powSum 19 1 = 827999310965760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 827999310965760 < 2 * 433209298270749) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 433209298270749) (s5 := 827999310965760) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_8_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 8 * 19 ^ 2 = 8230976667144231 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 8 * powSum 19 2 = 15773386873897728 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 47 := by
        by_contra hgt
        have h6 : 48 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 50 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 52 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 8230976667144231 * 48 * 50 * 52 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8230976667144231 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 8230976667144231) (s5 := 15773386873897728) (lo6 := 25) (ub6 := 47)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_3_8_2_p6 hp6 hlo hub)

lemma check_p_1_4 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 10 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 10 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 805336085485322391 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 805336085485322391 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea := by
        rw [show 805336085485322391 = (3 * 7 ^ 1 * 11 ^ 4) * 13 ^ 10 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 413128399307725101 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 413128399307725101 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 19 ^ ea := by
          rw [show 413128399307725101 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 = 166846478799 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 19 1 = 318915075200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 318915075200 < 2 * 166846478799) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 166846478799) (s5 := 318915075200) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 = 3170083097181 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 19 2 = 6075332182560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 6075332182560 < 2 * 3170083097181) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3170083097181) (s5 := 6075332182560) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 = 60231578846439 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 19 3 = 115447257222400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 70 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 115447257222400 < 2 * 60231578846439) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 60231578846439) (s5 := 115447257222400) (lo6 := 25) (ub6 := 70)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 = 1144399998082341 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 19 4 = 2193513832979360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 70 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2193513832979360 < 2 * 1144399998082341) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1144399998082341) (s5 := 2193513832979360) (lo6 := 25) (ub6 := 70)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 193403599675915629 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 193403599675915629 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 6 * 19 ^ ea := by
          rw [show 193403599675915629 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 6) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 = 28197054917031 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 6 * powSum 19 1 = 53896792009600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 53896792009600 < 2 * 28197054917031) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 28197054917031) (s5 := 53896792009600) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 = 535744043423589 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 6 * powSum 19 2 = 1026733887782880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1026733887782880 < 2 * 535744043423589) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 535744043423589) (s5 := 1026733887782880) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 6 * 19 ^ 3 = 10179136825048191 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 6 * powSum 19 3 = 19510638707475200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 44 := by
        by_contra hgt
        have h6 : 45 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 10179136825048191 * 45 * 47 * 49 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10179136825048191 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 10179136825048191) (s5 := 19510638707475200) (lo6 := 25) (ub6 := 44)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_6_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 90540743338586541 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 90540743338586541 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 8 * 19 ^ ea := by
          rw [show 90540743338586541 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 8) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 8 * 19 ^ 1 = 4765302280978239 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 8 * powSum 19 1 = 9108557993923200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 57 := by
        by_contra hgt
        have h6 : 58 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 60 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 62 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 4765302280978239 * 58 * 60 * 62 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4765302280978239 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 4765302280978239) (s5 := 9108557993923200) (lo6 := 25) (ub6 := 57)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_4_8_1_p6 hp6 hlo hub)

lemma check_p_1_6 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 576601575998366919 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 576601575998366919 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea := by
        rw [show 576601575998366919 = (3 * 7 ^ 1 * 11 ^ 6) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 138472399767963261 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 138472399767963261 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 19 ^ ea := by
          rw [show 138472399767963261 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 = 20188423934679 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 4 * powSum 19 1 = 38588961726080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 38588961726080 < 2 * 20188423934679) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 20188423934679) (s5 := 38588961726080) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_6_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 = 383580054758901 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 4 * powSum 19 2 = 735119720881824 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 735119720881824 < 2 * 383580054758901) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 383580054758901) (s5 := 735119720881824) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_6_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 19 ^ 3 = 7288021040419119 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 4 * powSum 19 3 = 13969204144840960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 49 := by
        by_contra hgt
        have h6 : 50 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 52 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 54 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 7288021040419119 * 50 * 52 * 54 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7288021040419119 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 7288021040419119) (s5 := 13969204144840960) (lo6 := 25) (ub6 := 49)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_6_4_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 64825029254254269 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 64825029254254269 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 6 * 19 ^ ea := by
          rw [show 64825029254254269 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 6) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 6 * 19 ^ 1 = 3411843644960751 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 6 * powSum 19 1 = 6521551992211840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 64 := by
        by_contra hgt
        have h6 : 65 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 67 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 69 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3411843644960751 * 65 * 67 * 69 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3411843644960751 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3411843644960751) (s5 := 6521551992211840) (lo6 := 25) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_6_6_1_p6 hp6 hlo hub)

lemma check_p_1_7 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6342617335982036109 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 6342617335982036109 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea := by
        rw [show 6342617335982036109 = (3 * 7 ^ 1 * 11 ^ 7) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 80168231444610309 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 80168231444610309 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4 * 19 ^ ea := by
          rw [show 80168231444610309 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 = 222072663281469 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 7 * powSum 13 4 * powSum 19 1 = 424478598789120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 424478598789120 < 2 * 222072663281469) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 222072663281469) (s5 := 424478598789120) (lo6 := 25) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_7_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4 * 19 ^ 2 = 4219380602347911 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 7 * powSum 13 4 * powSum 19 2 = 8086317306932736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 59 := by
        by_contra hgt
        have h6 : 60 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 62 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 64 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 4219380602347911 * 60 * 62 * 64 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4219380602347911 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 4219380602347911) (s5 := 8086317306932736) (lo6 := 25) (ub6 := 59)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_7_4_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 713075321796796959 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 713075321796796959 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 6 * 19 ^ ea := by
          rw [show 713075321796796959 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 6) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 6 * 19 ^ 1 = 37530280094568261 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 7 * powSum 13 6 * powSum 19 1 = 71737075260917760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 27 := by
        by_contra hgt
        have h6 : 28 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 30 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 32 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 37530280094568261 * 28 * 30 * 32 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 37530280094568261 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 37530280094568261) (s5 := 71737075260917760) (lo6 := 25) (ub6 := 27)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_7_6_1_p6 hp6 hlo hub)

lemma check_p_1_9 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 9 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4541163891442759581 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 4541163891442759581 ≤ 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ e4 * 19 ^ ea := by
        rw [show 4541163891442759581 = (3 * 7 ^ 1 * 11 ^ 9) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 510545052884097231 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 510545052884097231 ≤ 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4 * 19 ^ ea := by
          rw [show 510545052884097231 = (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4 * 19 ^ 1 = 26870792257057749 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 9 * powSum 13 4 * powSum 19 1 = 51361910691110400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 31 := by
        by_contra hgt
        have h6 : 32 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 34 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 36 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 26870792257057749 * 32 * 34 * 36 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26870792257057749 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 26870792257057749) (s5 := 51361910691110400) (lo6 := 25) (ub6 := 31)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t1_9_4_1_p6 hp6 hlo hub)

lemma check_p_3_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 19 ^ 7 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 288972606878656701 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 288972606878656701 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ ea := by
          rw [show 288972606878656701 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4) * 19 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 6142357221 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 11881344000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6142357221 - 11881344000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 11881344000 < 2 * 6142357221) hdef6)
        have hval : 11881344000 / (2 * 6142357221 - 11881344000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 11881344000 < 2 * 6142357221) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 6142357221) (s5 := 11881344000) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 = 116704787199 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 19 2 = 226339603200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 116704787199 - 226339603200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 226339603200 < 2 * 116704787199) hdef6)
        have hval : 226339603200 / (2 * 116704787199 - 226339603200) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 226339603200 < 2 * 116704787199) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 116704787199) (s5 := 226339603200) (lo6 := 33) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 = 2217390956781 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 19 3 = 4301046528000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2217390956781 - 4301046528000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4301046528000 < 2 * 2217390956781) hdef6)
        have hval : 4301046528000 / (2 * 2217390956781 - 4301046528000) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4301046528000 < 2 * 2217390956781) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2217390956781) (s5 := 4301046528000) (lo6 := 33) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 = 42130428178839 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 19 4 = 81720478099200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 42130428178839 - 81720478099200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 81720478099200 < 2 * 42130428178839) hdef6)
        have hval : 81720478099200 / (2 * 42130428178839 - 81720478099200) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 81720478099200 < 2 * 42130428178839) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 42130428178839) (s5 := 81720478099200) (lo6 := 33) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_4_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 = 15209084572560879 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 19 6 = 29501104475155200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 15209084572560879 - 29501104475155200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 29501104475155200 < 2 * 15209084572560879) hdef6)
        have hval : 29501104475155200 / (2 * 15209084572560879 - 29501104475155200) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 38 := by
        by_contra hgt
        have h6 : 39 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 41 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 43 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 15209084572560879 * 39 * 41 * 43 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15209084572560879 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 15209084572560879) (s5 := 29501104475155200) (lo6 := 33) (ub6 := 38)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_4_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2570335292762788551 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 2570335292762788551 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6 * 19 ^ ea := by
          rw [show 2570335292762788551 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 = 1038058370349 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 6 * powSum 19 1 = 2007952512000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1038058370349 - 2007952512000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2007952512000 < 2 * 1038058370349) hdef6)
        have hval : 2007952512000 / (2 * 1038058370349 - 2007952512000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2007952512000 < 2 * 1038058370349) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1038058370349) (s5 := 2007952512000) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 = 19723109036631 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 6 * powSum 19 2 = 38251495353600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 19723109036631 - 38251495353600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 38251495353600 < 2 * 19723109036631) hdef6)
        have hval : 38251495353600 / (2 * 19723109036631 - 38251495353600) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 38251495353600 < 2 * 19723109036631) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 19723109036631) (s5 := 38251495353600) (lo6 := 33) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 = 374739071695989 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 6 * powSum 19 3 = 726878809344000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 374739071695989 - 726878809344000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 726878809344000 < 2 * 374739071695989) hdef6)
        have hval : 726878809344000 / (2 * 374739071695989 - 726878809344000) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 726878809344000 < 2 * 374739071695989) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 374739071695989) (s5 := 726878809344000) (lo6 := 33) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_6_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 = 7120042362223791 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 6 * powSum 19 4 = 13810797775161600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7120042362223791 - 13810797775161600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 13810797775161600 < 2 * 7120042362223791) hdef6)
        have hval : 13810797775161600 / (2 * 7120042362223791 - 13810797775161600) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 50 := by
        by_contra hgt
        have h6 : 51 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 53 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 55 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 7120042362223791 * 51 * 53 * 55 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7120042362223791 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 7120042362223791) (s5 := 13810797775161600) (lo6 := 33) (ub6 := 50)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_6_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 63330903116622141 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 63330903116622141 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 8 * 19 ^ ea := by
          rw [show 63330903116622141 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 8) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 = 175431864588981 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 8 * powSum 19 1 = 339343979904000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 175431864588981 - 339343979904000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 339343979904000 < 2 * 175431864588981) hdef6)
        have hval : 339343979904000 / (2 * 175431864588981 - 339343979904000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 339343979904000 < 2 * 175431864588981) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 175431864588981) (s5 := 339343979904000) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_8_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 = 3333205427190639 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 8 * powSum 19 2 = 6464502817171200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3333205427190639 - 6464502817171200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 6464502817171200 < 2 * 3333205427190639) hdef6)
        have hval : 6464502817171200 / (2 * 3333205427190639 - 6464502817171200) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 64 := by
        by_contra hgt
        have h6 : 65 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 67 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 69 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3333205427190639 * 65 * 67 * 69 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3333205427190639 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3333205427190639) (s5 := 6464502817171200) (lo6 := 33) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_8_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 563311717195217991 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 563311717195217991 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 10 * 19 ^ ea := by
          rw [show 563311717195217991 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 10) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 10 * 19 ^ 1 = 29647985115537789 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 10 * powSum 19 1 = 57349132609152000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 29647985115537789 - 57349132609152000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 57349132609152000 < 2 * 29647985115537789) hdef6)
        have hval : 57349132609152000 / (2 * 29647985115537789 - 57349132609152000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 30 := by
        by_contra hgt
        have h6 : 31 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 33 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 35 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 29647985115537789 * 31 * 33 * 35 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 29647985115537789 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 29647985115537789) (s5 := 57349132609152000) (lo6 := 30) (ub6 := 30)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_1_10_1_p6 hp6 hlo hub)

lemma check_p_3_3 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 10 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 10 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3587406198980072469 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 3587406198980072469 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea := by
        rw [show 3587406198980072469 = (3 * 7 ^ 3 * 11 ^ 3) * 13 ^ 10 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1840299233279866359 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1840299233279866359 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 19 ^ ea := by
          rw [show 1840299233279866359 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 = 743225223741 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 19 1 = 1449523968000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 743225223741 - 1449523968000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1449523968000 < 2 * 743225223741) hdef6)
        have hval : 1449523968000 / (2 * 743225223741 - 1449523968000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 118 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1449523968000 < 2 * 743225223741) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 743225223741) (s5 := 1449523968000) (lo6 := 40) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 = 14121279251079 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 19 2 = 27613431590400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 44 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 14121279251079 - 27613431590400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 27613431590400 < 2 * 14121279251079) hdef6)
        have hval : 27613431590400 / (2 * 14121279251079 - 27613431590400) + 1 = 44 := by norm_num
        omega
      have hub6 : p6 ≤ 132 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 27613431590400 < 2 * 14121279251079) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 14121279251079) (s5 := 27613431590400) (lo6 := 44) (ub6 := 132)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 = 268304305770501 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 19 3 = 524727676416000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 268304305770501 - 524727676416000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 524727676416000 < 2 * 268304305770501) hdef6)
        have hval : 524727676416000 / (2 * 268304305770501 - 524727676416000) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 133 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 524727676416000 < 2 * 268304305770501) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 268304305770501) (s5 := 524727676416000) (lo6 := 45) (ub6 := 133)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 = 5097781809639519 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 19 4 = 9969898328102400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5097781809639519 - 9969898328102400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 9969898328102400 < 2 * 5097781809639519) hdef6)
        have hval : 9969898328102400 / (2 * 5097781809639519 - 9969898328102400) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 56 := by
        by_contra hgt
        have h6 : 57 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 59 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 61 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5097781809639519 * 57 * 59 * 61 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5097781809639519 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5097781809639519) (s5 := 9969898328102400) (lo6 := 45) (ub6 := 56)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 861525125829078711 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 861525125829078711 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 6 * 19 ^ ea := by
          rw [show 861525125829078711 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 6) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 = 125605062812229 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 6 * powSum 19 1 = 244970206464000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 125605062812229 - 244970206464000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 244970206464000 < 2 * 125605062812229) hdef6)
        have hval : 244970206464000 / (2 * 125605062812229 - 244970206464000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 118 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 244970206464000 < 2 * 125605062812229) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 125605062812229) (s5 := 244970206464000) (lo6 := 40) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 = 2386496193432351 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 6 * powSum 19 2 = 4666682433139200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 44 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2386496193432351 - 4666682433139200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4666682433139200 < 2 * 2386496193432351) hdef6)
        have hval : 4666682433139200 / (2 * 2386496193432351 - 4666682433139200) + 1 = 44 := by norm_num
        omega
      have hub6 : p6 ≤ 72 := by
        by_contra hgt
        have h6 : 73 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 75 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 77 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2386496193432351 * 73 * 75 * 77 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2386496193432351 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2386496193432351) (s5 := 4666682433139200) (lo6 := 44) (ub6 := 72)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_3_6_2_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 = 45343427675214669 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 6 * powSum 19 3 = 88679214739968000 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 45343427675214669 - 88679214739968000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 88679214739968000 < 2 * 45343427675214669) hdef6)
        have hval : 88679214739968000 / (2 * 45343427675214669 - 88679214739968000) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 45343427675214669 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 45343427675214669 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 403317856690067319 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 403317856690067319 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 8 * 19 ^ ea := by
          rw [show 403317856690067319 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 8) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · exfalso
      have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 = 21227255615266701 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 8 * powSum 19 1 = 41399965548288000 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 21227255615266701 - 41399965548288000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 41399965548288000 < 2 * 21227255615266701) hdef6)
        have hval : 41399965548288000 / (2 * 21227255615266701 - 41399965548288000) + 1 = 40 := by norm_num
        omega
      have h6 : 40 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 42 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 44 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 21227255615266701 * 40 * 42 * 44 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21227255615266701 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_4 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 233499811767933711 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 233499811767933711 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea := by
        rw [show 233499811767933711 = (3 * 7 ^ 3 * 11 ^ 4) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 56075599906034709 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 56075599906034709 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 19 ^ ea := by
          rw [show 56075599906034709 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 = 8175477461151 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 4 * powSum 19 1 = 15945753760000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 8175477461151 - 15945753760000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 15945753760000 < 2 * 8175477461151) hdef6)
        have hval : 15945753760000 / (2 * 8175477461151 - 15945753760000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 119 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 15945753760000 < 2 * 8175477461151) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 8175477461151) (s5 := 15945753760000) (lo6 := 40) (ub6 := 119)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_4_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 = 155334071761869 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 4 * powSum 19 2 = 303766609128000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 155334071761869 - 303766609128000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 303766609128000 < 2 * 155334071761869) hdef6)
        have hval : 303766609128000 / (2 * 155334071761869 - 303766609128000) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 133 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 303766609128000 < 2 * 155334071761869) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 155334071761869) (s5 := 303766609128000) (lo6 := 45) (ub6 := 133)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_4_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 = 2951347363475511 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 4 * powSum 19 3 = 5772362861120000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2951347363475511 - 5772362861120000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5772362861120000 < 2 * 2951347363475511) hdef6)
        have hval : 5772362861120000 / (2 * 2951347363475511 - 5772362861120000) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 67 := by
        by_contra hgt
        have h6 : 68 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 70 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 72 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2951347363475511 * 68 * 70 * 72 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2951347363475511 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2951347363475511) (s5 := 5772362861120000) (lo6 := 45) (ub6 := 67)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_4_4_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 498777704427361359 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 498777704427361359 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 6 * 19 ^ ea := by
          rw [show 498777704427361359 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 6) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 = 1381655690934519 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 6 * powSum 19 1 = 2694839600480000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1381655690934519 - 2694839600480000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2694839600480000 < 2 * 1381655690934519) hdef6)
        have hval : 2694839600480000 / (2 * 1381655690934519 - 2694839600480000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 87 := by
        by_contra hgt
        have h6 : 88 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 90 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 92 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1381655690934519 * 88 * 90 * 92 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1381655690934519 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1381655690934519) (s5 := 2694839600480000) (lo6 := 40) (ub6 := 87)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_4_6_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 = 26251458127755861 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 6 * powSum 19 2 = 51336694389144000 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 26251458127755861 - 51336694389144000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 51336694389144000 < 2 * 26251458127755861) hdef6)
        have hval : 51336694389144000 / (2 * 26251458127755861 - 51336694389144000) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 26251458127755861 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26251458127755861 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_6 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 167180338603076799 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 167180338603076799 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea := by
        rw [show 167180338603076799 = (3 * 7 ^ 3 * 11 ^ 6) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 357113030980536831 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 357113030980536831 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4 * 19 ^ ea := by
          rw [show 357113030980536831 = (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 = 989232772799271 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 6 * powSum 13 4 * powSum 19 1 = 1929448086304000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 989232772799271 - 1929448086304000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1929448086304000 < 2 * 989232772799271) hdef6)
        have hval : 1929448086304000 / (2 * 989232772799271 - 1929448086304000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := by
        by_contra hgt
        have h6 : 99 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 101 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 103 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 989232772799271 * 99 * 101 * 103 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 989232772799271 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 989232772799271) (s5 := 1929448086304000) (lo6 := 40) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_6_4_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 = 18795422683186149 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 6 * powSum 13 4 * powSum 19 2 = 36755986044091200 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 18795422683186149 - 36755986044091200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 36755986044091200 < 2 * 18795422683186149) hdef6)
        have hval : 36755986044091200 / (2 * 18795422683186149 - 36755986044091200) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18795422683186149 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18795422683186149 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_7 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 7 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1838983724633844789 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 1838983724633844789 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ e4 * 19 ^ ea := by
        rw [show 1838983724633844789 = (3 * 7 ^ 3 * 11 ^ 7) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 206749649515047639 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 206749649515047639 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4 * 19 ^ ea := by
          rw [show 206749649515047639 = (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 = 10881560500791981 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 7 * powSum 13 4 * powSum 19 1 = 21223929939456000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 10881560500791981 - 21223929939456000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 21223929939456000 < 2 * 10881560500791981) hdef6)
        have hval : 21223929939456000 / (2 * 10881560500791981 - 21223929939456000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 43 := by
        by_contra hgt
        have h6 : 44 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 46 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 48 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 10881560500791981 * 44 * 46 * 48 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10881560500791981 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 10881560500791981) (s5 := 21223929939456000) (lo6 := 40) (ub6 := 43)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t3_7_4_1_p6 hp6 hlo hub)

lemma check_p_4_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 4 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 10 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 10 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 207535895808764523 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 207535895808764523 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea := by
        rw [show 207535895808764523 = (3 * 7 ^ 4 * 11 ^ 1) * 13 ^ 10 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 106463592007926153 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 106463592007926153 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 19 ^ ea := by
          rw [show 106463592007926153 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 42996500547 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 83199111360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 42996500547 - 83199111360)
          (deficient_lower_p hp6.pos he6 (by norm_num : 83199111360 < 2 * 42996500547) hdef6)
        have hval : 83199111360 / (2 * 42996500547 - 83199111360) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 83199111360 < 2 * 42996500547) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 42996500547) (s5 := 83199111360) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 = 816933510393 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 19 2 = 1584943071408 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 816933510393 - 1584943071408)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1584943071408 < 2 * 816933510393) hdef6)
        have hval : 1584943071408 / (2 * 816933510393 - 1584943071408) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1584943071408 < 2 * 816933510393) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 816933510393) (s5 := 1584943071408) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 = 15521736697467 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 19 3 = 30118078312320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 15521736697467 - 30118078312320)
          (deficient_lower_p hp6.pos he6 (by norm_num : 30118078312320 < 2 * 15521736697467) hdef6)
        have hval : 30118078312320 / (2 * 15521736697467 - 30118078312320) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 30118078312320 < 2 * 15521736697467) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 15521736697467) (s5 := 30118078312320) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 = 294912997251873 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 19 4 = 572247647889648 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 294912997251873 - 572247647889648)
          (deficient_lower_p hp6.pos he6 (by norm_num : 572247647889648 < 2 * 294912997251873) hdef6)
        have hval : 572247647889648 / (2 * 294912997251873 - 572247647889648) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 572247647889648 < 2 * 294912997251873) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 294912997251873) (s5 := 572247647889648) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17992347049339519857 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 17992347049339519857 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6 * 19 ^ ea := by
          rw [show 17992347049339519857 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 = 7266408592443 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 6 * powSum 19 1 = 14060687465280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7266408592443 - 14060687465280)
          (deficient_lower_p hp6.pos he6 (by norm_num : 14060687465280 < 2 * 7266408592443) hdef6)
        have hval : 14060687465280 / (2 * 7266408592443 - 14060687465280) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 14060687465280 < 2 * 7266408592443) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 7266408592443) (s5 := 14060687465280) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 = 138061763256417 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 6 * powSum 19 2 = 267856096213584 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 138061763256417 - 267856096213584)
          (deficient_lower_p hp6.pos he6 (by norm_num : 267856096213584 < 2 * 138061763256417) hdef6)
        have hval : 267856096213584 / (2 * 138061763256417 - 267856096213584) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 267856096213584 < 2 * 138061763256417) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 138061763256417) (s5 := 267856096213584) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 = 2623173501871923 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 6 * powSum 19 3 = 5089968862431360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2623173501871923 - 5089968862431360)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5089968862431360 < 2 * 2623173501871923) hdef6)
        have hval : 5089968862431360 / (2 * 2623173501871923 - 5089968862431360) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 70 := by
        by_contra hgt
        have h6 : 71 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 73 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 75 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2623173501871923 * 71 * 73 * 75 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2623173501871923 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2623173501871923) (s5 := 5089968862431360) (lo6 := 33) (ub6 := 70)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_6_3_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 = 49840296535566537 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 6 * powSum 19 4 = 96710111420569104 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 49840296535566537 - 96710111420569104)
          (deficient_lower_p hp6.pos he6 (by norm_num : 96710111420569104 < 2 * 49840296535566537) hdef6)
        have hval : 96710111420569104 / (2 * 49840296535566537 - 96710111420569104) + 1 = 33 := by norm_num
        omega
      have h6 : 33 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 35 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 37 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 49840296535566537 * 33 * 35 * 37 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 49840296535566537 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 443316321816354987 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 443316321816354987 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 8 * 19 ^ ea := by
          rw [show 443316321816354987 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 8) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 = 1228023052122867 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 8 * powSum 19 1 = 2376256219277760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1228023052122867 - 2376256219277760)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2376256219277760 < 2 * 1228023052122867) hdef6)
        have hval : 2376256219277760 / (2 * 1228023052122867 - 2376256219277760) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2376256219277760 < 2 * 1228023052122867) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1228023052122867) (s5 := 2376256219277760) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_8_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 = 23332437990334473 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 8 * powSum 19 2 = 45267680977241328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 23332437990334473 - 45267680977241328)
          (deficient_lower_p hp6.pos he6 (by norm_num : 45267680977241328 < 2 * 23332437990334473) hdef6)
        have hval : 45267680977241328 / (2 * 23332437990334473 - 45267680977241328) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 33 := by
        by_contra hgt
        have h6 : 34 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 36 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 38 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 23332437990334473 * 34 * 36 * 38 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 23332437990334473 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 23332437990334473) (s5 := 45267680977241328) (lo6 := 33) (ub6 := 33)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_1_8_2_p6 hp6 hlo hub)

lemma check_p_4_3 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 4 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 148590789306866907 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 148590789306866907 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea := by
        rw [show 148590789306866907 = (3 * 7 ^ 4 * 11 ^ 3) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12882094632959064513 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 12882094632959064513 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 19 ^ ea := by
          rw [show 12882094632959064513 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 = 5202576566187 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 19 1 = 10150291585920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5202576566187 - 10150291585920)
          (deficient_lower_p hp6.pos he6 (by norm_num : 10150291585920 < 2 * 5202576566187) hdef6)
        have hval : 10150291585920 / (2 * 5202576566187 - 10150291585920) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 120 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 10150291585920 < 2 * 5202576566187) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 5202576566187) (s5 := 10150291585920) (lo6 := 40) (ub6 := 120)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 = 98848954757553 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 19 2 = 193363054711776 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 98848954757553 - 193363054711776)
          (deficient_lower_p hp6.pos he6 (by norm_num : 193363054711776 < 2 * 98848954757553) hdef6)
        have hval : 193363054711776 / (2 * 98848954757553 - 193363054711776) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 134 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 193363054711776 < 2 * 98848954757553) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 98848954757553) (s5 := 193363054711776) (lo6 := 45) (ub6 := 134)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_3_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 = 1878130140393507 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 19 3 = 3674405554103040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1878130140393507 - 3674405554103040)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3674405554103040 < 2 * 1878130140393507) hdef6)
        have hval : 3674405554103040 / (2 * 1878130140393507 - 3674405554103040) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 79 := by
        by_contra hgt
        have h6 : 80 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 82 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 84 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1878130140393507 * 80 * 82 * 84 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1878130140393507 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1878130140393507) (s5 := 3674405554103040) (lo6 := 45) (ub6 := 79)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_3_4_3_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 = 35684472667476633 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 19 4 = 69814213042537056 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 35684472667476633 - 69814213042537056)
          (deficient_lower_p hp6.pos he6 (by norm_num : 69814213042537056 < 2 * 35684472667476633) hdef6)
        have hval : 69814213042537056 / (2 * 35684472667476633 - 69814213042537056) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 35684472667476633 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35684472667476633 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 317403993726502683 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 317403993726502683 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 6 * 19 ^ ea := by
          rw [show 317403993726502683 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 6) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 = 879235439685603 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 6 * powSum 19 1 = 1715403870764160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 879235439685603 - 1715403870764160)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1715403870764160 < 2 * 879235439685603) hdef6)
        have hval : 1715403870764160 / (2 * 879235439685603 - 1715403870764160) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 102 := by
        by_contra hgt
        have h6 : 103 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 105 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 107 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 879235439685603 * 103 * 105 * 107 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 879235439685603 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 879235439685603) (s5 := 1715403870764160) (lo6 := 40) (ub6 := 102)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_3_6_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 = 16705473354026457 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 6 * powSum 19 2 = 32678443738057248 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 16705473354026457 - 32678443738057248)
          (deficient_lower_p hp6.pos he6 (by norm_num : 32678443738057248 < 2 * 16705473354026457) hdef6)
        have hval : 32678443738057248 / (2 * 16705473354026457 - 32678443738057248) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16705473354026457 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16705473354026457 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_4_4 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 4 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1634498682375535977 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 1634498682375535977 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea := by
        rw [show 1634498682375535977 = (3 * 7 ^ 4 * 11 ^ 4) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 392529199342242963 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 392529199342242963 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 19 ^ ea := by
          rw [show 392529199342242963 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 = 57228342228057 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 4 * powSum 19 1 = 111660140704400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 57228342228057 - 111660140704400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 111660140704400 < 2 * 57228342228057) hdef6)
        have hval : 111660140704400 / (2 * 57228342228057 - 111660140704400) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 120 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 111660140704400 < 2 * 57228342228057) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 57228342228057) (s5 := 111660140704400) (lo6 := 40) (ub6 := 120)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_4_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 = 1087338502333083 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 4 * powSum 19 2 = 2127125680418820 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1087338502333083 - 2127125680418820)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2127125680418820 < 2 * 1087338502333083) hdef6)
        have hval : 2127125680418820 / (2 * 1087338502333083 - 2127125680418820) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 95 := by
        by_contra hgt
        have h6 : 96 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 98 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 100 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1087338502333083 * 96 * 98 * 100 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1087338502333083 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1087338502333083) (s5 := 2127125680418820) (lo6 := 45) (ub6 := 95)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_4_4_2_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 = 20659431544328577 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 4 * powSum 19 3 = 40420970934992800 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 46 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 20659431544328577 - 40420970934992800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 40420970934992800 < 2 * 20659431544328577) hdef6)
        have hval : 40420970934992800 / (2 * 20659431544328577 - 40420970934992800) + 1 = 46 := by norm_num
        omega
      have h6 : 46 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 48 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 50 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 20659431544328577 * 46 * 48 * 50 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20659431544328577 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 183760206894291027 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 183760206894291027 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 6 * 19 ^ ea := by
          rw [show 183760206894291027 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 6) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 = 9671589836541633 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 6 * powSum 19 1 = 18870614302361200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 9671589836541633 - 18870614302361200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 18870614302361200 < 2 * 9671589836541633) hdef6)
        have hval : 18870614302361200 / (2 * 9671589836541633 - 18870614302361200) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 44 := by
        by_contra hgt
        have h6 : 45 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 9671589836541633 * 45 * 47 * 49 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9671589836541633 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 9671589836541633) (s5 := 18870614302361200) (lo6 := 40) (ub6 := 44)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_4_6_1_p6 hp6 hlo hub)

lemma check_p_4_6 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 4 * powSum 11 6 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1170262370221537593 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 1170262370221537593 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ e4 * 19 ^ ea := by
        rw [show 1170262370221537593 = (3 * 7 ^ 4 * 11 ^ 6) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 131567958782303043 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 131567958782303043 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4 * 19 ^ ea := by
          rw [show 131567958782303043 = (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 = 6924629409594897 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 6 * powSum 13 4 * powSum 19 1 = 13510960224343760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6924629409594897 - 13510960224343760)
          (deficient_lower_p hp6.pos he6 (by norm_num : 13510960224343760 < 2 * 6924629409594897) hdef6)
        have hval : 13510960224343760 / (2 * 6924629409594897 - 13510960224343760) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 50 := by
        by_contra hgt
        have h6 : 51 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 53 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 55 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 6924629409594897 * 51 * 53 * 55 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6924629409594897 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 6924629409594897) (s5 := 13510960224343760) (lo6 := 40) (ub6 := 50)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t4_6_4_1_p6 hp6 hlo hub)

lemma check_p_6_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 6 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 60173129554020483 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 60173129554020483 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea := by
        rw [show 60173129554020483 = (3 * 7 ^ 6 * 11 ^ 1) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 19 ^ 6 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5216716008388381497 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 5216716008388381497 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 19 ^ ea := by
          rw [show 5216716008388381497 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4) * 19 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 2106828526803 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 4076994083520 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2106828526803 - 4076994083520)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4076994083520 < 2 * 2106828526803) hdef6)
        have hval : 4076994083520 / (2 * 2106828526803 - 4076994083520) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4076994083520 < 2 * 2106828526803) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2106828526803) (s5 := 4076994083520) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 = 40029742009257 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 19 2 = 77666737291056 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 40029742009257 - 77666737291056)
          (deficient_lower_p hp6.pos he6 (by norm_num : 77666737291056 < 2 * 40029742009257) hdef6)
        have hval : 77666737291056 / (2 * 40029742009257 - 77666737291056) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 77666737291056 < 2 * 40029742009257) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 40029742009257) (s5 := 77666737291056) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 = 760565098175883 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 19 3 = 1475871858234240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 760565098175883 - 1475871858234240)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1475871858234240 < 2 * 760565098175883) hdef6)
        have hval : 1475871858234240 / (2 * 760565098175883 - 1475871858234240) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1475871858234240 < 2 * 760565098175883) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 760565098175883) (s5 := 1475871858234240) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 = 14450736865341777 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 19 4 = 28041769156154736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 14450736865341777 - 28041769156154736)
          (deficient_lower_p hp6.pos he6 (by norm_num : 28041769156154736 < 2 * 14450736865341777) hdef6)
        have hval : 28041769156154736 / (2 * 14450736865341777 - 28041769156154736) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 39 := by
        by_contra hgt
        have h6 : 40 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 42 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 44 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 14450736865341777 * 40 * 42 * 44 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14450736865341777 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 14450736865341777) (s5 := 28041769156154736) (lo6 := 33) (ub6 := 39)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 128535501591724227 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 128535501591724227 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 6 * 19 ^ ea := by
          rw [show 128535501591724227 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 6) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 = 356054021029707 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 6 * powSum 19 1 = 689013844848960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 356054021029707 - 689013844848960)
          (deficient_lower_p hp6.pos he6 (by norm_num : 689013844848960 < 2 * 356054021029707) hdef6)
        have hval : 689013844848960 / (2 * 356054021029707 - 689013844848960) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 689013844848960 < 2 * 356054021029707) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 356054021029707) (s5 := 689013844848960) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 = 6765026399564433 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 6 * powSum 19 2 = 13125713744372688 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6765026399564433 - 13125713744372688)
          (deficient_lower_p hp6.pos he6 (by norm_num : 13125713744372688 < 2 * 6765026399564433) hdef6)
        have hval : 13125713744372688 / (2 * 6765026399564433 - 13125713744372688) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 50 := by
        by_contra hgt
        have h6 : 51 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 53 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 55 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 6765026399564433 * 51 * 53 * 55 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6765026399564433 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 6765026399564433) (s5 := 13125713744372688) (lo6 := 33) (ub6 := 50)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_1_6_2_p6 hp6 hlo hub)

lemma check_p_6_3 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 6 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 7280948676036478443 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 7280948676036478443 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea := by
        rw [show 7280948676036478443 = (3 * 7 ^ 6 * 11 ^ 3) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 92028376879281843 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 92028376879281843 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4 * 19 ^ ea := by
          rw [show 92028376879281843 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 = 254926251743163 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 3 * powSum 13 4 * powSum 19 1 = 497393278189440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 254926251743163 - 497393278189440)
          (deficient_lower_p hp6.pos he6 (by norm_num : 497393278189440 < 2 * 254926251743163) hdef6)
        have hval : 497393278189440 / (2 * 254926251743163 - 497393278189440) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 120 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 497393278189440 < 2 * 254926251743163) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 254926251743163) (s5 := 497393278189440) (lo6 := 40) (ub6 := 120)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 = 4843598783120097 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 3 * powSum 13 4 * powSum 19 2 = 9475341949508832 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4843598783120097 - 9475341949508832)
          (deficient_lower_p hp6.pos he6 (by norm_num : 9475341949508832 < 2 * 4843598783120097) hdef6)
        have hval : 9475341949508832 / (2 * 4843598783120097 - 9475341949508832) + 1 = 45 := by norm_num
        omega
      have hub6 : p6 ≤ 57 := by
        by_contra hgt
        have h6 : 58 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 60 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 62 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 4843598783120097 * 58 * 60 * 62 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4843598783120097 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 4843598783120097) (s5 := 9475341949508832) (lo6 := 45) (ub6 := 57)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_3_4_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 818568194347296393 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 818568194347296393 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 6 * 19 ^ ea := by
          rw [show 818568194347296393 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 6) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · exfalso
      have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 = 43082536544594547 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 3 * powSum 13 6 * powSum 19 1 = 84059689071573120 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 43082536544594547 - 84059689071573120)
          (deficient_lower_p hp6.pos he6 (by norm_num : 84059689071573120 < 2 * 43082536544594547) hdef6)
        have hval : 84059689071573120 / (2 * 43082536544594547 - 84059689071573120) + 1 = 40 := by norm_num
        omega
      have h6 : 40 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 42 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 44 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 43082536544594547 * 40 * 42 * 44 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 43082536544594547 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_6_4 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 6 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 473907901990540017 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 473907901990540017 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea := by
        rw [show 473907901990540017 = (3 * 7 ^ 6 * 11 ^ 4) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 53279586614321067 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 53279586614321067 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4 * 19 ^ ea := by
          rw [show 53279586614321067 = (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 = 2804188769174793 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 4 * powSum 13 4 * powSum 19 1 = 5471665809590800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 41 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2804188769174793 - 5471665809590800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5471665809590800 < 2 * 2804188769174793) hdef6)
        have hval : 5471665809590800 / (2 * 2804188769174793 - 5471665809590800) + 1 = 41 := by norm_num
        omega
      have hub6 : p6 ≤ 68 := by
        by_contra hgt
        have h6 : 69 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 71 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 73 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2804188769174793 * 69 * 71 * 73 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2804188769174793 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2804188769174793) (s5 := 5471665809590800) (lo6 := 41) (ub6 := 68)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t6_4_4_1_p6 hp6 hlo hub)

lemma check_p_7_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 7 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 8 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 8 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 421211906878143381 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 421211906878143381 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea := by
        rw [show 421211906878143381 = (3 * 7 ^ 7 * 11 ^ 1) * 13 ^ 8 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 ∨ e4 = 6 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl | rfl
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 19 ^ 4 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 101155158057392439 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 101155158057392439 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ ea := by
          rw [show 101155158057392439 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4) * 19 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 14747799687621 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 28538988288000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 14747799687621 - 28538988288000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 28538988288000 < 2 * 14747799687621) hdef6)
        have hval : 28538988288000 / (2 * 14747799687621 - 28538988288000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 28538988288000 < 2 * 14747799687621) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 14747799687621) (s5 := 28538988288000) (lo6 := 30) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t7_1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 = 280208194064799 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 4 * powSum 19 2 = 543667726886400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 280208194064799 - 543667726886400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 543667726886400 < 2 * 280208194064799) hdef6)
        have hval : 543667726886400 / (2 * 280208194064799 - 543667726886400) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 98 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 543667726886400 < 2 * 280208194064799) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 280208194064799) (s5 := 543667726886400) (lo6 := 33) (ub6 := 98)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t7_1_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 = 5323955687231181 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 4 * powSum 19 3 = 10331113760256000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5323955687231181 - 10331113760256000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 10331113760256000 < 2 * 5323955687231181) hdef6)
        have hval : 10331113760256000 / (2 * 5323955687231181 - 10331113760256000) + 1 = 33 := by norm_num
        omega
      have hub6 : p6 ≤ 55 := by
        by_contra hgt
        have h6 : 56 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 58 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 60 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5323955687231181 * 56 * 58 * 60 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5323955687231181 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5323955687231181) (s5 := 10331113760256000) (lo6 := 33) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t7_1_4_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 899748511142069589 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 899748511142069589 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ ea := by
          rw [show 899748511142069589 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 6) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 = 2492378147207949 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 6 * powSum 19 1 = 4823101933824000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2492378147207949 - 4823101933824000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4823101933824000 < 2 * 2492378147207949) hdef6)
        have hval : 4823101933824000 / (2 * 2492378147207949 - 4823101933824000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := by
        by_contra hgt
        have h6 : 72 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 74 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 76 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2492378147207949 * 72 * 74 * 76 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2492378147207949 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2492378147207949) (s5 := 4823101933824000) (lo6 := 30) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t7_1_6_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 = 47355184796951031 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 6 * powSum 19 2 = 91880091839347200 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 33 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 47355184796951031 - 91880091839347200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 91880091839347200 < 2 * 47355184796951031) hdef6)
        have hval : 91880091839347200 / (2 * 47355184796951031 - 91880091839347200) + 1 = 33 := by norm_num
        omega
      have h6 : 33 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 35 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 37 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 47355184796951031 * 33 * 35 * 37 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 47355184796951031 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_7_3 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 7 * powSum 11 3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 301577755812161829 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 301577755812161829 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ e4 * 19 ^ ea := by
        rw [show 301577755812161829 = (3 * 7 ^ 7 * 11 ^ 3) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 19 ^ 3 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 644198638154972901 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 644198638154972901 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ ea := by
          rw [show 644198638154972901 = (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4) * 19 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 = 1784483762202141 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 3 * powSum 13 4 * powSum 19 1 = 3481756571136000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 40 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1784483762202141 - 3481756571136000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3481756571136000 < 2 * 1784483762202141) hdef6)
        have hval : 3481756571136000 / (2 * 1784483762202141 - 3481756571136000) + 1 = 40 := by norm_num
        omega
      have hub6 : p6 ≤ 80 := by
        by_contra hgt
        have h6 : 81 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 83 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 85 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1784483762202141 * 81 * 83 * 85 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1784483762202141 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1784483762202141) (s5 := 3481756571136000) (lo6 := 40) (ub6 := 80)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t7_3_4_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 = 33905191481840679 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 3 * powSum 13 4 * powSum 19 2 = 66327462680140800 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 45 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 33905191481840679 - 66327462680140800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 66327462680140800 < 2 * 33905191481840679) hdef6)
        have hval : 66327462680140800 / (2 * 33905191481840679 - 66327462680140800) + 1 = 45 := by norm_num
        omega
      have h6 : 45 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 47 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 49 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 33905191481840679 * 45 * 47 * 49 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 33905191481840679 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_7_4 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (_hdef7 : 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (_hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (_hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (_hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 7 * powSum 11 4 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3317355313933780119 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 3317355313933780119 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ e4 * 19 ^ ea := by
        rw [show 3317355313933780119 = (3 * 7 ^ 7 * 11 ^ 4) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 372957106300247469 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 372957106300247469 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ ea := by
          rw [show 372957106300247469 = (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · exfalso
      have hw : 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 = 19629321384223551 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 4 * powSum 13 4 * powSum 19 1 = 38301700531520000 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 41 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 19629321384223551 - 38301700531520000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 38301700531520000 < 2 * 19629321384223551) hdef6)
        have hval : 38301700531520000 / (2 * 19629321384223551 - 38301700531520000) + 1 = 41 := by norm_num
        omega
      have h6 : 41 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 43 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 45 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19629321384223551 * 41 * 43 * 45 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 19629321384223551 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_10_1 {n e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 10 * powSum 11 1 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he4_cut : 6 ≤ e4
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h4 : 13 ^ 6 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_cut
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 854885704492326507 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 854885704492326507 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ e4 * 19 ^ ea := by
        rw [show 854885704492326507 = (3 * 7 ^ 10 * 11 ^ 1) * 13 ^ 6 * 19 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_act : e4 = 4 := by rcases he4_or with rfl | rfl | rfl | rfl <;> omega
  rcases he4_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 19 ^ 2 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 96111410564226057 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 96111410564226057 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4 * 19 ^ ea := by
          rw [show 96111410564226057 = (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4) * 19 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 = 5058495292854003 := by norm_num
      have hs : 4 * powSum 7 10 * powSum 11 1 * powSum 13 4 * powSum 19 1 = 9788874675875520 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot19_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5058495292854003 - 9788874675875520)
          (deficient_lower_p hp6.pos he6 (by norm_num : 9788874675875520 < 2 * 5058495292854003) hdef6)
        have hval : 9788874675875520 / (2 * 5058495292854003 - 9788874675875520) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 56 := by
        by_contra hgt
        have h6 : 57 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 59 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 61 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5058495292854003 * 57 * 59 * 61 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5058495292854003 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5058495292854003) (s5 := 9788874675875520) (lo6 := 30) (ub6 := 56)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot19_s7
        (fun hlo hub => ok_t10_1_4_1_p6 hp6 hlo hub)


lemma check_all_tuples {n w7 s7 e2 e3 e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 4 ≤ e4) (hea : 1 ≤ ea)
    (he2_big : ¬ 12 ≤ e2) (he3_big : ¬ 10 ≤ e3) (he4_big : ¬ 12 ≤ e4) (hea_big : ¬ 8 ≤ ea)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 19 ea < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea))
    (hdef6 : 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he2_ne2 : e2 ≠ 2 := by
    rintro rfl; have hq : 19 ∣ powSum 7 2 := ⟨3, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne5 : e4 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 13 5 := ⟨57462, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he4_ne7 : e4 ≠ 7 := by
    rintro rfl; have hq : 7 ∣ powSum 13 7 := ⟨9711080, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he4_ne9 : e4 ≠ 9 := by
    rintro rfl; have hq : 7 ∣ powSum 13 9 := ⟨1641172522, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he4_ne11 : e4 ≠ 11 := by
    rintro rfl; have hq : 7 ∣ powSum 13 11 := ⟨277358156220, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have hea_ne5 : ea ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 19 5 := ⟨373380, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 := split_e2 he2 he2_big he2_ne2 he2_ne5 he2_ne8 he2_ne9 he2_ne11
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  have he4_or : e4 = 4 ∨ e4 = 6 ∨ e4 = 8 ∨ e4 = 10 := split_e4 he4 he4_big he4_ne5 he4_ne7 he4_ne9 he4_ne11
  have hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := split_ea hea hea_big hea_ne5
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_p_1_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_1_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_1_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_1_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_1_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_1_9 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
  · by_cases he3_cut : 9 ≤ e3
    · exfalso
      have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
      have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1316668820595829701 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1316668820595829701 ≤ 3 * 7 ^ 3 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea := by
          rw [show 1316668820595829701 = (3 * 7 ^ 3) * 11 ^ 9 * 13 ^ 4 * 19 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl | rfl | rfl
    · exact check_p_3_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_3_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_3_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_3_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_3_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
  · by_cases he3_cut : 7 ≤ e3
    · exfalso
      have h3 : 11 ^ 7 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
      have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 76170923505543867 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 76170923505543867 ≤ 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea := by
          rw [show 76170923505543867 = (3 * 7 ^ 4) * 11 ^ 7 * 13 ^ 4 * 19 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl | rfl
    · exact check_p_4_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_4_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_4_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_4_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
  · by_cases he3_cut : 6 ≤ e3
    · exfalso
      have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
      have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 339306841070149953 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 339306841070149953 ≤ 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea := by
          rw [show 339306841070149953 = (3 * 7 ^ 6) * 11 ^ 6 * 13 ^ 4 * 19 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl
    · exact check_p_6_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_6_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_6_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
  · by_cases he3_cut : 6 ≤ e3
    · exfalso
      have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
      have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2375147887491049671 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 2375147887491049671 ≤ 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea := by
          rw [show 2375147887491049671 = (3 * 7 ^ 7) * 11 ^ 6 * 13 ^ 4 * 19 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl
    · exact check_p_7_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_7_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
    · exact check_p_7_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7
  · by_cases he3_cut : 3 ≤ e3
    · exfalso
      have h3 : 11 ^ 3 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
      have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 612077930435334363 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 612077930435334363 ≤ 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea := by
          rw [show 612077930435334363 = (3 * 7 ^ 10) * 11 ^ 3 * 13 ^ 4 * 19 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl
    · exact check_p_10_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot19_s7

/- ## Section 5: `CovBad BAD39039` lifting from `3003` across `7^(e2-1)`, `11^(e3-1)`, `13^(e4-1)`, `19^ea`, `p6^e6`, `p7^e7` -/

lemma powSum_mul_sub_lt (p : ℕ) (hp : 1 < p) : ∀ e, (p - 1) * powSum p e < p * p ^ e
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    have ih := powSum_mul_sub_lt p hp e
    rw [powSum, pow_succ]
    have hmul : (p - 1) * (powSum p e * p + 1) = (p - 1) * powSum p e * p + (p - 1) := by ring
    have hstep : (p - 1) * powSum p e * p + p ≤ p * p ^ e * p := by
      have : ((p - 1) * powSum p e + 1) * p ≤ (p * p ^ e) * p := Nat.mul_le_mul_right p ih
      linarith only [this, show ((p - 1) * powSum p e + 1) * p = (p - 1) * powSum p e * p + p by ring]
    have hrhs : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

lemma coprime_3003e_gt13 {q : ℕ} (e2 e3 e4 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w5_gt_pa {q : ℕ} (e2 e3 e4 ea : ℕ) (hq : q.Prime) (hqpa : 19 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea) q :=
  Nat.Coprime.mul_left (coprime_3003e_gt13 e2 e3 e4 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq hqpa)

lemma covBad_of_w7 {n e2 e3 e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 4 ≤ e4) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    : ∃ U7, CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7) U7 ∧
      77 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w4 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 2342
  have he4_1 : 1 ≤ e4 := by omega
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_3003 e2 e3 e4 he2 he3 he4_1
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hU4_ge : 5145374 ≤ U4 := by
    have h7p : 1 ≤ 7 ^ (e2 - 1) := pow_pos (by decide : 0 < 7) (e2 - 1)
    have h11p : 1 ≤ 11 ^ (e3 - 1) := pow_pos (by decide : 0 < 11) (e3 - 1)
    have h13p : 13 ^ 3 ≤ 13 ^ (e4 - 1) := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have h1 : 1 * 1 * 13 ^ 3 * 2342 ≤ U4 :=
      Nat.mul_le_mul_right 2342 (Nat.mul_le_mul (Nat.mul_le_mul h7p h11p) h13p)
    have h2 : 5145374 = 1 * 1 * 13 ^ 3 * 2342 := by norm_num
    rw [h2]; exact h1
  have hrat4 : 77 * w4 ≤ 100 * U4 := by
    have hbase : 77 * 3003 ≤ 100 * 2342 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 3003 = w4 := by
      have h7 : 7 ^ (e2 - 1) * 7 ^ 1 = 7 ^ e2 := by rw [← pow_add, Nat.sub_add_cancel he2]
      have h11 : 11 ^ (e3 - 1) * 11 ^ 1 = 11 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      have h13 : 13 ^ (e4 - 1) * 13 ^ 1 = 13 ^ e4 := by rw [← pow_add, Nat.sub_add_cancel he4_1]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 3003
          = 3 * (7 ^ (e2 - 1) * 7 ^ 1) * (11 ^ (e3 - 1) * 11 ^ 1) * (13 ^ (e4 - 1) * 13 ^ 1) := by ring
        _ = w4 := by rw [h7, h11, h13]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * (77 * 3003) = 77 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * (100 * 2342) = 100 * U4 by dsimp only [U4]; ring]
  have hpa_pr : Nat.Prime 19 := by norm_num
  have hcov5 := covBad_lift_new_prime_pow hpa_pr hw4_pos
    (coprime_3003e_gt13 e2 e3 e4 hpa_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 19 + 30 ≤ U4) ea
  set w5 := w4 * 19 ^ ea
  set U5 := 19 ^ ea * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) ea)
  have hap : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
  have hU5_ge : 97762106 ≤ U5 := by
    have h2 : 97762106 = 19 * 5145374 := by norm_num
    rw [h2]; exact Nat.mul_le_mul hap hU4_ge
  have hrat5 : 77 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (19 ^ ea) hrat4
    linarith only [h1, show 19 ^ ea * (77 * w4) = 77 * w5 by dsimp [w5]; ring,
      show 19 ^ ea * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hw5_ge : 125354229 ≤ w5 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have h1 : 3 * 7 * 11 * 13 ^ 4 * 19 ≤ w5 := by
      dsimp only [w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p) h4p) hap
    have h2 : 125354229 = 3 * 7 * 11 * 13 ^ 4 * 19 := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pa e2 e3 e4 ea hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 e4 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 20000 := by
    by_contra hge
    have hge' : 20000 ≤ p6 := not_lt.mp hge
    have h1 : 20000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 20000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 20000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 125354229 * 20000 * 20000 * 20000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (2 + 1) * p6 + 30 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_39039 bad_run_39039 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 77 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (77 * w5) = 77 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 3133855725 ≤ w6 := by
    have h1 : 125354229 * 25 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 3133855725 = 125354229 * 25 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 565000 := by
    by_contra hge
    have hge' : 565000 ≤ p7 := not_lt.mp hge
    have h1 : 565000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 565000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 3133855725 * 565000 * 565000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 30 ≤ U6 := by linarith only [hw6_ge, hrat6, hp7_lt]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_39039 bad_run_39039 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 77 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (77 * w6) = 77 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

lemma d7_mul_p8_lt {w7 s7 p8 e8 : ℕ} (hp8 : 1 < p8) (hdef7 : s7 < 2 * w7)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8) :
    (2 * w7 - s7) * p8 < 2 * w7 := by
  have hps : (p8 - 1) * powSum p8 e8 < p8 * p8 ^ e8 := powSum_mul_sub_lt p8 hp8 e8
  have h1 : (p8 - 1) * (2 * (w7 * p8 ^ e8)) < (p8 - 1) * (s7 * powSum p8 e8) :=
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h2 : (p8 - 1) * (s7 * powSum p8 e8) = s7 * ((p8 - 1) * powSum p8 e8) := by ring
  have h3 : s7 * ((p8 - 1) * powSum p8 e8) ≤ s7 * (p8 * p8 ^ e8) :=
    Nat.mul_le_mul_left s7 (le_of_lt hps)
  have h4 : (2 * w7 * (p8 - 1)) * p8 ^ e8 < (s7 * p8) * p8 ^ e8 := by
    have ha : (2 * w7 * (p8 - 1)) * p8 ^ e8 = (p8 - 1) * (2 * (w7 * p8 ^ e8)) := by ring
    have hb : (s7 * p8) * p8 ^ e8 = s7 * (p8 * p8 ^ e8) := by ring
    omega
  have h5 : 2 * w7 * (p8 - 1) < s7 * p8 := lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
  have h6 : 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * p8 := by
    have : (p8 - 1) + 1 = p8 := by omega
    calc 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * ((p8 - 1) + 1) := by ring
      _ = 2 * w7 * p8 := by rw [this]
  have h7 : (2 * w7 - s7) * p8 + s7 * p8 = 2 * w7 * p8 := by
    have : (2 * w7 - s7) + s7 = 2 * w7 := by omega
    calc (2 * w7 - s7) * p8 + s7 * p8 = ((2 * w7 - s7) + s7) * p8 := by ring
      _ = 2 * w7 * p8 := by rw [this]
  omega

lemma lt_div4_of_mul8 {w d p : ℕ} (hd : 8 ≤ d) (hlt : d * p < 2 * w) : 4 * p < w := by
  have h1 : 8 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

/- ## Section 6: Main assembly for `39039_13p4_19_r3` -/

lemma main_factored {n e2 e3 e4 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 4 ≤ e4) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he2_big : 12 ≤ e2
  · exfalso
    have h2 : 7 ^ 12 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 12 * 11 * 13 ^ 4 * 19 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3) h4) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he3_big : 10 ≤ e3
  · exfalso
    have h2 : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3 : 11 ^ 10 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 ^ 10 * 13 ^ 4 * 19 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3) h4) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he4_big : 12 ≤ e4
  · exfalso
    have h2 : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 12 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_big
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 * 13 ^ 12 * 19 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3) h4) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases hea_big : 8 ≤ ea
  · exfalso
    have h2 : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have ha : 19 ^ 8 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_big
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 * 13 ^ 4 * 19 ^ 8 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3) h4) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ ea
  set s5 := 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 19 ea
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) ea)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pa e2 e3 e4 ea hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 e4 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 e4 ea hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hpa_pr : Nat.Prime 19 := by norm_num
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime 3 (7 ^ e2) := ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3) (13 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    have hc4 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) (19 ^ ea) :=
      (coprime_3003e_gt13 e2 e3 e4 hpa_pr (by norm_num)).pow_right ea
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    rw [h3, ← powSum_eq_sigma (by decide : Nat.Prime 7), ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma (by decide : Nat.Prime 13), ← powSum_eq_sigma hpa_pr]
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
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]; exact hdef_of_fac hw5_pos
      (hgt1_mul (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7)) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]; exact hdef_of_fac hw6_pos
      (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (by rw [hn_eq]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]; exact hdef_of_fac hw7_pos (hgt1_pow hp8.one_lt he8) hn_eq
  have hdef_prev8 : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j) := by
    intro j hj
    have hsigj : sigma 1 (w7 * p8 ^ j) = s7 * powSum p8 j := by
      rw [sigma_mul_coprime (hcop78p.pow_right j), hsig7, powSum_eq_sigma hp8]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w7 * p8 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w7 (Nat.pow_dvd_pow p8 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp8.one_lt hj) hw7_pos
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n
      unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rwa [hsig_n, hn_eq] at h2n
  have h7_w7 : 7 ∣ w7 := by
    have hd : 7 ∣ 7 ^ e2 := dvd_pow_self 7 (Nat.ne_of_gt he2)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ ea := dvd_pow_self 19 (Nat.ne_of_gt hea)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have h2_s7 : 2 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨2, by norm_num⟩ : 2 ∣ 4) _) _) _) _) _) _
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → 7 ≤ q → ¬ q ∣ s7 := by
      intro q hqw hq7 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      have hle : q ≤ 2 * w7 - s7 := Nat.le_of_dvd (by omega) hqd
      omega
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 he4 hea he2_big he3_big he4_big hea_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h7_w7 (by norm_num))
      (hnot_dvd h11_w7 (by norm_num))
      (hnot_dvd h19_w7 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he2 he3 he4 hea hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 84614104575 ≤ w7 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have hap : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have h6p : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 7 * 11 * 13 ^ 4 * 19 * 25 * 27 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p) h4p) hap) h6p) h7p
    have h2 : 84614104575 = 3 * 7 * 11 * 13 ^ 4 * 19 * 25 * 27 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 77 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 30 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_39039 bad_run_39039 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 77 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (77 * w7) = 77 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD39039 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h2_sn : 2 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h2_s7 _
    have hE_even : E % 2 = 0 := by
      rcases h2_sn with ⟨k, hk⟩; dsimp only [E]; rw [hk]; omega
    have hE_cases : E = 2 ∨ E = 6 ∨ E = 26 ∨ E = 30 := by
      simp only [BAD39039, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hE_even; exact absurd hE_even (by decide)
      · exact Or.inr (Or.inl h)
      · rw [h] at hE_even; exact absurd hE_even (by decide)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 26 → ¬ q ∣ 30 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq2 hq6 hq26 hq30 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h2 | h6 | h26 | h30
      · rw [h2] at hqE; exact hq2 hqE
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h26] at hqE; exact hq26 hqE
      · rw [h30] at hqE; exact hq30 hqE
    have hnot7_sn := hnot_sn h7_w7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnot11_sn := hnot_sn h11_w7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnot19_sn := hnot_sn h19_w7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 he4 hea he2_big he3_big he4_big hea_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
    have hs7_30 : 30 < s7 := by
      have h7_ge : 8 ≤ powSum 7 e2 := le_trans (by decide : 8 ≤ powSum 7 1) (powSum_mono_right (by decide) he2)
      have hpos : 1 ≤ powSum 11 e3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e3) (powSum_pos 13 e4))
          (powSum_pos 19 ea)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 4 * powSum 7 e2 * (powSum 11 e3 * powSum 13 e4 * powSum 19 ea * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      have hge32 : 32 ≤ 4 * powSum 7 e2 := by omega
      have hge : 32 * 1 ≤ s7 := by rw [hmul]; exact Nat.mul_le_mul hge32 hpos
      omega
    have hkill8 : hasKill39039 (powSum p8 e8) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot19_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_30 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  dsimp only at hx2_le hx3_le hx4_le hx5_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
        he1]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx2_le hx3_le hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox3003_13p4_19_r3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.OddWeirdBox3003_13p4_19_r3.main
