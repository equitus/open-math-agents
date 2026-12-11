import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1`

Proves `closes [(3, 1, true), (5, 2, true), (11, 2, false), (13, 1, false), (67, 1, false)] 153 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `10725 = 3 * 5^2 * 11 * 13`:** `BAD10725 = [2, 7, 10]` (`H = 10`, `step = 1`,
   `U = 10096`, `94 * 10725 ≤ 100 * 10096`), lifted across `11^(e11 - 1) * 13^(e13 - 1)` and unconditionally
   across `67^e5`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 6` and `E ∉ {2, 10}` checker:** A single `decide +kernel` certificate across the
   17 surviving `(e11, e13, e5)` tuples (with `3 ∤ s`) first proves `6 ≤ 2 * w7 - s7` (since
   `2 * w7 - s7 ≤ 5`, `4 ∣ s7`, `Odd w7` force `2 * w7 - s7 = 2`, hence `3, 11, 13, 67 ∤ s7`),
   which yields `3 * p8 < w7` and `2 * p8 + 10 ≤ U7`, lifting `CovBad BAD10725` across `p8^e8`.
3. **Final elimination:** `4 ∣ 124 ∣ sigma 1 n` and `Odd n` force `E % 4 = 2`, leaving `E ∈ {2, 10}`
   from `BAD10725`; reusing the same checker eliminates both excess values.
-/

namespace OMA.OddWeirdBox10725_67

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

/- ## Section 3: `CovBad` base `10725 = 3 * 5^2 * 11 * 13` (`BAD10725 = [2, 7, 10]`, `step = 1`) -/

def BAD10725 : List ℕ := [2, 7, 10]

lemma ok_props_bad10725 : checkBadProps BAD10725 10 1 = true := by decide
lemma bad_le_10725 : ∀ b ∈ BAD10725, b ≤ 10 := (checkBadProps_sound ok_props_bad10725).1
lemma bad_run_10725 : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD10725 := (checkBadProps_sound ok_props_bad10725).2

lemma ok_cov_10725 :
    checkCovBad BAD10725 10 10725 37 [1, 3, 5, 11, 13, 15]
      [25, 33, 39, 55, 65, 75, 143, 165, 195, 275, 325, 429, 715, 825, 975, 2145, 3575] = true := by
  decide +kernel

lemma ok_mod_10725_11 : checkModCover 10725 11 22 [1, 3, 5, 13] = true := by decide +kernel
lemma ok_mod_10725_13 : checkModCover 10725 13 42 [1, 3, 5, 33] = true := by decide +kernel

lemma covBad_base_10725 : CovBad BAD10725 10725 10096 := by
  have h := covBad_of_check ok_cov_10725
  have hu : 37 + ([25, 33, 39, 55, 65, 75, 143, 165, 195, 275, 325, 429, 715, 825, 975, 2145, 3575] : List ℕ).sum = 10096 := by decide
  rwa [hu] at h

lemma covBad_lift_10725_e11_e13 (e11 e13 : ℕ) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) :
    CovBad BAD10725 (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13) (11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 10096) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 11) (by omega : 0 < 10725)
    covBad_base_10725 bad_le_10725 ok_mod_10725_11 (by omega : 11 * (10 + 1) + 22 ≤ 10096 + 1) (e11 - 1)
  have hm1_pos : 0 < 10725 * 11 ^ (e11 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 10096 ≤ 11 ^ (e11 - 1) * 10096 := Nat.le_mul_of_pos_left 10096 (pow_pos (by decide) _)
  have hmc13 := modCover_mul_right (checkModCover_sound ok_mod_10725_13) (11 ^ (e11 - 1))
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 13) hm1_pos h1 bad_le_10725
    hmc13.1 hmc13.2 (by linarith only [hU1_ge] : 13 * (10 + 1) + 42 ≤ 11 ^ (e11 - 1) * 10096 + 1) (e13 - 1)
  have hm : 10725 * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 := by
    have hp11 : 11 ^ 1 * 11 ^ (e11 - 1) = 11 ^ e11 := by rw [← pow_add, Nat.add_sub_cancel' he11]
    have hp13 : 13 ^ 1 * 13 ^ (e13 - 1) = 13 ^ e13 := by rw [← pow_add, Nat.add_sub_cancel' he13]
    calc 10725 * 11 ^ (e11 - 1) * 13 ^ (e13 - 1)
        = 3 * 5 ^ 2 * (11 ^ 1 * 11 ^ (e11 - 1)) * (13 ^ 1 * 13 ^ (e13 - 1)) := by ring
      _ = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 := by rw [hp11, hp13]
  have hu : 13 ^ (e13 - 1) * (11 ^ (e11 - 1) * 10096) = 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 10096 := by ring
  rwa [hm, hu] at h2

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 6` and `E ∉ {2, 10}` (`3 ∤ s`) -/

def hasSmallFactor73 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0 || Nat.beq (p % 47) 0 || Nat.beq (p % 53) 0 ||
  Nat.beq (p % 59) 0 || Nat.beq (p % 61) 0 || Nat.beq (p % 67) 0 || Nat.beq (p % 71) 0 ||
  Nat.beq (p % 73) 0

def checkE8Pow (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      Nat.beq (s8p % 3) 0 ||
        (!Nat.beq (s7 * s8p - 2 * w7 * pe8) 2 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 10)
    else
      checkE8Pow w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      Nat.beq ((q + 1) % 3) 0

def checkW7 (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 5 then false
    else
      let ok1 := checkE8One w7 s7 p7 d7 2 && checkE8One w7 s7 p7 d7 10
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
        if Nat.beq (s7p % 3) 0 then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 p7 w7 s7
      okCur && checkP7Pow w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
     hasSmallFactor73 p7 then true
  else checkP7Pow w6 s6 p7 5 p7 (p7 + 1)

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
    checkB7Loop w6 s6 lo7 ub7 65 b7_0

def checkP6Pow (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let okCur :=
        if Nat.beq (s6p % 3) 0 then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 w6 s6 p6
      okCur && checkP6Pow w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
     hasSmallFactor73 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow w5 s5 p6 5 p6 (p6 + 1)

def checkBoxB6 (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness lemmas -/

lemma hasSmallFactor73_false_of_prime {p : ℕ} (hp : p.Prime) (h73 : 73 < p) :
    hasSmallFactor73 p = false := by
  have hnd : ∀ q : ℕ, q.Prime → q ≤ 73 → Nat.beq (p % q) 0 = false := fun q hq hq73 =>
    beq_false (fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega)
  simp only [hasSmallFactor73,
    hnd 11 (by decide) (by decide), hnd 13 (by decide) (by decide), hnd 17 (by decide) (by decide),
    hnd 19 (by decide) (by decide), hnd 23 (by decide) (by decide), hnd 29 (by decide) (by decide),
    hnd 31 (by decide) (by decide), hnd 37 (by decide) (by decide), hnd 41 (by decide) (by decide),
    hnd 43 (by decide) (by decide), hnd 47 (by decide) (by decide), hnd 53 (by decide) (by decide),
    hnd 59 (by decide) (by decide), hnd 61 (by decide) (by decide), hnd 67 (by decide) (by decide),
    hnd 71 (by decide) (by decide), hnd 73 (by decide) (by decide), Bool.or_false]

lemma checkW7_d7_ge6 {p7 w7 s7 : ℕ}
    (hdef7 : s7 < 2 * w7) (hchk : checkW7 p7 w7 s7 = true) :
    6 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hble : Nat.ble (2 * w7 - s7) 5 = true := Nat.ble_eq.mpr (by omega)
  rw [hble] at hchk; exact Bool.false_ne_true hchk

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    powSum q e8 % 3 ≠ 0 →
    (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨
     s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 10) → False
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hdef_prev, h3, hE => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul, beq_false h3] at h
      simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases hE with h2 | h10
      · rw [h2] at h; exact Bool.false_ne_true h.1.symm
      · rw [h10] at h; exact Bool.false_ne_true h.2.symm
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hdef_prev h3 hE

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8)
    (hE_pos : 0 < E) (hs7_E : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (h3 : (p8 + 1) % 3 ≠ 0)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E = true) :
    s7 * (p8 + 1) - 2 * (w7 * p8) ≠ E := by
  intro hE
  set d7 := 2 * w7 - s7
  have hd7_pos : 0 < d7 := by omega
  have hmul : d7 * p8 = s7 - E := by
    have : s7 + d7 = 2 * w7 := by omega
    have h1 : 2 * (w7 * p8) = s7 * p8 + d7 * p8 := by
      calc 2 * (w7 * p8) = (2 * w7) * p8 := by ring
        _ = (s7 + d7) * p8 := by rw [this]
        _ = s7 * p8 + d7 * p8 := by ring
    have h2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p8 d7
  have hdiv : (s7 - E) / d7 = p8 := by rw [← hmul, Nat.mul_div_right p8 hd7_pos]
  simp only [checkE8One] at hchk
  have hc : (Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0) = false := by
    simp [ble_false hs7_E, hmod]
  rw [hc] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have hns := prime_not_dvd_small hp8 hp8_7
  have hbad : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8) || Nat.beq (p8 % 2) 0 ||
      Nat.beq (p8 % 3) 0 || Nat.beq (p8 % 5) 0 || Nat.beq (p8 % 7) 0 ||
      Nat.beq ((p8 + 1) % 3) 0) = false := by
    simp [ble_false hp78, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
      beq_false hns.2.2.1, beq_false hns.2.2.2, beq_false h3]
  rw [hbad] at hchk; exact Bool.false_ne_true hchk

lemma checkW7_elim_sound {w7 s7 p7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_10 : 10 < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hdef_prev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (h3 : powSum p8 e8 % 3 ≠ 0)
    (hchk : checkW7 p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 10) : False := by
  have hd7_6 : 6 ≤ 2 * w7 - s7 := checkW7_d7_ge6 hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 5 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd7_pos : 0 < d7 := by omega
  by_cases he8_1 : e8 = 1
  · subst he8_1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at h3 hE
    rw [pow_one] at hlim hE
    rcases hE with h2 | h10
    · exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim h3 hchk.1.1 h2
    · exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim h3 hchk.1.2 h10
  · have he8_2 : 2 ≤ e8 := by omega
    have huq : d7 * p8 < 2 * w7 ∧ 2 * w7 < d7 * (p8 + 1) :=
      unique_q_bounds hp8 he8_2 hdef7 hab (hdef_prev (e8 - 1) (by omega))
    obtain ⟨hmod_ne, hp8_eq⟩ := unique_q_eq hd7_pos huq.1 huq.2
    have hlim2 : w7 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p8 ^ e8 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp8.pos he8_2
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have hlim_p7 : w7 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p8 * p8 := Nat.mul_le_mul (le_of_lt hp78) (le_of_lt hp78)
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim2, show w7 * p7 * p7 = w7 * (p7 * p7) by ring, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have h2 := hchk.2
    have hf1 : (Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0) = false := by
      simp [ble_false hlim_p7, beq_false hmod_ne]
    rw [hf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [← hp8_eq] at h2
    have hf2 : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8 * p8)) = false := by
      simp [ble_false hp78, ble_false hlim2]
    rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE8Pow w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE8Pow_sound 5 hp8.pos hstart e8 he8_2 hlim hab hdef_prev h3 hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkP7Pow w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    ¬ 3 ∣ s6 * powSum p7 e7 →
    checkW7 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7, hke, hlim, hdef, hnot3 => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      have h3 : powSum p7 e7 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
      rw [beq_false h3] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP7Pow w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hnext e7 (by omega) hlim hdef hnot3

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT →
    checkP7 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have hlim_b : w6 * b7 * (b7 + 2) < LIMIT := by
      have h1 : b7 * (b7 + 2) ≤ p7 * (p7 + 2) := Nat.mul_le_mul hb7 (by omega)
      have h2 := Nat.mul_le_mul_left w6 h1
      linarith only [h2, hlim, show w6 * b7 * (b7 + 2) = w6 * (b7 * (b7 + 2)) by ring,
        show w6 * p7 * (p7 + 2) = w6 * (p7 * (p7 + 2)) by ring]
    have hf : (Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2))) = false := by
      simp [blt_false (by omega : b7 ≤ ub7), ble_false hlim_b]
    rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p7 < b7 + 210
    · have hr_mem : p7 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp7 hp7_7
      have hp7_eq : b7 + p7 % 210 = p7 := by omega
      have hall := List.all_eq_true.mp h.1 (p7 % 210) hr_mem
      rwa [hp7_eq] at hall
    · have hmod' : (b7 + 210) % 210 = 0 := by omega
      exact checkB7Loop_sound fuel hmod' h.2 hp7 hp7_7 hlo hub (by omega) hlim

lemma checkW6_sound {w6 s6 p6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp7_73 : 73 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hnot3 : ¬ 3 ∣ s6 * powSum p7 e7)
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
  have hp7_chk := checkB7Loop_sound 65 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor73 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor73_false_of_prime hp7 hp7_73]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 5 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 5 hp7.pos hstart e7 he7 hlim7e hdef7 hnot3

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    ¬ 3 ∣ s5 * powSum p6 e6 →
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hdef, hnot3 => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      have h3 : powSum p6 e6 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
      rw [beq_false h3] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP6Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hnext e6 (by omega) hlim hdef hnot3

lemma checkP6_sound {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_73 : 73 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot3_6 : ¬ 3 ∣ s5 * powSum p6 e6)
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
      hasSmallFactor73 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor73_false_of_prime hp6 hp6_73]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow w5 s5 p6 5 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 5 hp6.pos hstart e6 he6 hlim6e hdef6 hnot3_6

lemma get_checkW7_case {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 73 < lo6) (hs5_lt : s5 < 2 * w5) (hub_ok : (3 * s5) / (2 * w5 - s5) + 1 ≤ ub6)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot3_7 : ¬ 3 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 (by omega) hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  have hd_pos : 0 < 2 * w5 - s5 := by omega
  have hp6_ub : p6 ≤ ub6 :=
    le_trans (le_div_add_one_of_mul_lt hd_pos (d_bound_tail3 hs5_lt (by omega) hab3)) hub_ok
  have hnot3_6 : ¬ 3 ∣ s5 * powSum p6 e6 := fun h => hnot3_7 (dvd_mul_of_dvd_left h _)
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hnot3_6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hnot3_7 hchk_w6

lemma size_kill_bound {n w5 m p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6_lo : 153 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hm : m ≤ w5) (hbig : LIMIT ≤ m * 153 * 155 * 157) : False := by
  have h6 : 153 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
  have h7 : 155 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
  have h8 : 157 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
  have hle : m * 153 * 155 * 157 ≤ n := by
    rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
  exact absurd (lt_of_le_of_lt (le_trans hbig hle) hsize) (lt_irrefl LIMIT)

lemma size_kill_p678 {n w5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6_lo : 153 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hbig : LIMIT ≤ w5 * 153 * 155 * 157) : False :=
  size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq le_rfl hbig

/- ### Kernel certificates for `10725_67` -/

theorem ok_t2_1_1_0 : checkBoxB6 7904325 15700384 153 436 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_1_210 : checkBoxB6 7904325 15700384 153 436 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_1_420 : checkBoxB6 7904325 15700384 153 436 420 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 436) :
    checkP6 7904325 15700384 153 436 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_420 _ hr

theorem ok_t2_1_3_0 : checkBoxB6 35482514925 70494724160 153 450 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_3_210 : checkBoxB6 35482514925 70494724160 153 450 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_3_420 : checkBoxB6 35482514925 70494724160 153 450 420 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 450) :
    checkP6 35482514925 70494724160 153 450 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_3_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_3_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_3_420 _ hr

theorem ok_t2_1_4_0 : checkBoxB6 2377328499975 4723146749608 153 450 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_4_210 : checkBoxB6 2377328499975 4723146749608 153 450 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_1_4_420 : checkBoxB6 2377328499975 4723146749608 153 450 420 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 450) :
    checkP6 2377328499975 4723146749608 153 450 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_4_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_4_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_4_420 _ hr

theorem ok_t2_3_1_0 : checkBoxB6 1335830925 2669065280 153 3084 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_210 : checkBoxB6 1335830925 2669065280 153 3084 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_420 : checkBoxB6 1335830925 2669065280 153 3084 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_630 : checkBoxB6 1335830925 2669065280 153 3084 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_840 : checkBoxB6 1335830925 2669065280 153 3084 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_1050 : checkBoxB6 1335830925 2669065280 153 3084 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_1260 : checkBoxB6 1335830925 2669065280 153 3084 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_1470 : checkBoxB6 1335830925 2669065280 153 3084 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_1680 : checkBoxB6 1335830925 2669065280 153 3084 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_1890 : checkBoxB6 1335830925 2669065280 153 3084 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_2100 : checkBoxB6 1335830925 2669065280 153 3084 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_2310 : checkBoxB6 1335830925 2669065280 153 3084 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_2520 : checkBoxB6 1335830925 2669065280 153 3084 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_2730 : checkBoxB6 1335830925 2669065280 153 3084 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_1_2940 : checkBoxB6 1335830925 2669065280 153 3084 2940 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 3084) :
    checkP6 1335830925 2669065280 153 3084 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_2310 _ hr
  · have hp_eq : 2520 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_2520 _ hr
  · have hp_eq : 2730 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_2730 _ hr
  · have hp_eq : 2940 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_2940 _ hr

theorem ok_t2_3_3_0 : checkBoxB6 5996545022325 11984103107200 153 4001 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_210 : checkBoxB6 5996545022325 11984103107200 153 4001 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_420 : checkBoxB6 5996545022325 11984103107200 153 4001 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_630 : checkBoxB6 5996545022325 11984103107200 153 4001 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_840 : checkBoxB6 5996545022325 11984103107200 153 4001 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_1050 : checkBoxB6 5996545022325 11984103107200 153 4001 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_1260 : checkBoxB6 5996545022325 11984103107200 153 4001 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_1470 : checkBoxB6 5996545022325 11984103107200 153 4001 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_1680 : checkBoxB6 5996545022325 11984103107200 153 4001 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_1890 : checkBoxB6 5996545022325 11984103107200 153 4001 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_2100 : checkBoxB6 5996545022325 11984103107200 153 4001 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_2310 : checkBoxB6 5996545022325 11984103107200 153 4001 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_2520 : checkBoxB6 5996545022325 11984103107200 153 4001 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_2730 : checkBoxB6 5996545022325 11984103107200 153 4001 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_2940 : checkBoxB6 5996545022325 11984103107200 153 4001 2940 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_3150 : checkBoxB6 5996545022325 11984103107200 153 4001 3150 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_3360 : checkBoxB6 5996545022325 11984103107200 153 4001 3360 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_3570 : checkBoxB6 5996545022325 11984103107200 153 4001 3570 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_3780 : checkBoxB6 5996545022325 11984103107200 153 4001 3780 MOD210_COP = true := by decide +kernel
theorem ok_t2_3_3_3990 : checkBoxB6 5996545022325 11984103107200 153 4001 3990 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 4001) :
    checkP6 5996545022325 11984103107200 153 4001 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 10
  · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 := by omega
    rcases hq with h|h|h|h|h|h|h|h|h|h
    · have hp_eq : 0 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_0 _ hr
    · have hp_eq : 210 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_210 _ hr
    · have hp_eq : 420 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_420 _ hr
    · have hp_eq : 630 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_630 _ hr
    · have hp_eq : 840 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_840 _ hr
    · have hp_eq : 1050 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_1050 _ hr
    · have hp_eq : 1260 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_1260 _ hr
    · have hp_eq : 1470 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_1470 _ hr
    · have hp_eq : 1680 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_1680 _ hr
    · have hp_eq : 1890 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_1890 _ hr
  · have hq : p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 := by omega
    rcases hq with h|h|h|h|h|h|h|h|h|h
    · have hp_eq : 2100 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_2100 _ hr
    · have hp_eq : 2310 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_2310 _ hr
    · have hp_eq : 2520 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_2520 _ hr
    · have hp_eq : 2730 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_2730 _ hr
    · have hp_eq : 2940 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_2940 _ hr
    · have hp_eq : 3150 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_3150 _ hr
    · have hp_eq : 3360 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_3360 _ hr
    · have hp_eq : 3570 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_3570 _ hr
    · have hp_eq : 3780 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_3780 _ hr
    · have hp_eq : 3990 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_3990 _ hr

theorem ok_t2_4_1_0 : checkBoxB6 17365802025 34698970096 153 3190 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_210 : checkBoxB6 17365802025 34698970096 153 3190 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_420 : checkBoxB6 17365802025 34698970096 153 3190 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_630 : checkBoxB6 17365802025 34698970096 153 3190 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_840 : checkBoxB6 17365802025 34698970096 153 3190 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_1050 : checkBoxB6 17365802025 34698970096 153 3190 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_1260 : checkBoxB6 17365802025 34698970096 153 3190 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_1470 : checkBoxB6 17365802025 34698970096 153 3190 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_1680 : checkBoxB6 17365802025 34698970096 153 3190 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_1890 : checkBoxB6 17365802025 34698970096 153 3190 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_2100 : checkBoxB6 17365802025 34698970096 153 3190 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_2310 : checkBoxB6 17365802025 34698970096 153 3190 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_2520 : checkBoxB6 17365802025 34698970096 153 3190 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_2730 : checkBoxB6 17365802025 34698970096 153 3190 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_2940 : checkBoxB6 17365802025 34698970096 153 3190 2940 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_1_3150 : checkBoxB6 17365802025 34698970096 153 3190 3150 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 3190) :
    checkP6 17365802025 34698970096 153 3190 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_2310 _ hr
  · have hp_eq : 2520 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_2520 _ hr
  · have hp_eq : 2730 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_2730 _ hr
  · have hp_eq : 2940 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_2940 _ hr
  · have hp_eq : 3150 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_3150 _ hr

theorem ok_t2_4_3_0 : checkBoxB6 77955085290225 155798375731040 153 4181 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_210 : checkBoxB6 77955085290225 155798375731040 153 4181 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_420 : checkBoxB6 77955085290225 155798375731040 153 4181 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_630 : checkBoxB6 77955085290225 155798375731040 153 4181 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_840 : checkBoxB6 77955085290225 155798375731040 153 4181 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_1050 : checkBoxB6 77955085290225 155798375731040 153 4181 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_1260 : checkBoxB6 77955085290225 155798375731040 153 4181 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_1470 : checkBoxB6 77955085290225 155798375731040 153 4181 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_1680 : checkBoxB6 77955085290225 155798375731040 153 4181 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_1890 : checkBoxB6 77955085290225 155798375731040 153 4181 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_2100 : checkBoxB6 77955085290225 155798375731040 153 4181 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_2310 : checkBoxB6 77955085290225 155798375731040 153 4181 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_2520 : checkBoxB6 77955085290225 155798375731040 153 4181 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_2730 : checkBoxB6 77955085290225 155798375731040 153 4181 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_2940 : checkBoxB6 77955085290225 155798375731040 153 4181 2940 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_3150 : checkBoxB6 77955085290225 155798375731040 153 4181 3150 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_3360 : checkBoxB6 77955085290225 155798375731040 153 4181 3360 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_3570 : checkBoxB6 77955085290225 155798375731040 153 4181 3570 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_3780 : checkBoxB6 77955085290225 155798375731040 153 4181 3780 MOD210_COP = true := by decide +kernel
theorem ok_t2_4_3_3990 : checkBoxB6 77955085290225 155798375731040 153 4181 3990 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 4181) :
    checkP6 77955085290225 155798375731040 153 4181 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 10
  · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 := by omega
    rcases hq with h|h|h|h|h|h|h|h|h|h
    · have hp_eq : 0 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_0 _ hr
    · have hp_eq : 210 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_210 _ hr
    · have hp_eq : 420 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_420 _ hr
    · have hp_eq : 630 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_630 _ hr
    · have hp_eq : 840 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_840 _ hr
    · have hp_eq : 1050 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_1050 _ hr
    · have hp_eq : 1260 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_1260 _ hr
    · have hp_eq : 1470 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_1470 _ hr
    · have hp_eq : 1680 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_1680 _ hr
    · have hp_eq : 1890 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_1890 _ hr
  · have hq : p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 := by omega
    rcases hq with h|h|h|h|h|h|h|h|h|h
    · have hp_eq : 2100 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_2100 _ hr
    · have hp_eq : 2310 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_2310 _ hr
    · have hp_eq : 2520 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_2520 _ hr
    · have hp_eq : 2730 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_2730 _ hr
    · have hp_eq : 2940 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_2940 _ hr
    · have hp_eq : 3150 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_3150 _ hr
    · have hp_eq : 3360 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_3360 _ hr
    · have hp_eq : 3570 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_3570 _ hr
    · have hp_eq : 3780 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_3780 _ hr
    · have hp_eq : 3990 + p6 % 210 = p6 := by omega
      rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_3990 _ hr

theorem ok_t2_6_1_0 : checkBoxB6 2934820542225 5864141646608 153 3199 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_210 : checkBoxB6 2934820542225 5864141646608 153 3199 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_420 : checkBoxB6 2934820542225 5864141646608 153 3199 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_630 : checkBoxB6 2934820542225 5864141646608 153 3199 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_840 : checkBoxB6 2934820542225 5864141646608 153 3199 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_1050 : checkBoxB6 2934820542225 5864141646608 153 3199 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_1260 : checkBoxB6 2934820542225 5864141646608 153 3199 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_1470 : checkBoxB6 2934820542225 5864141646608 153 3199 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_1680 : checkBoxB6 2934820542225 5864141646608 153 3199 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_1890 : checkBoxB6 2934820542225 5864141646608 153 3199 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_2100 : checkBoxB6 2934820542225 5864141646608 153 3199 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_2310 : checkBoxB6 2934820542225 5864141646608 153 3199 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_2520 : checkBoxB6 2934820542225 5864141646608 153 3199 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_2730 : checkBoxB6 2934820542225 5864141646608 153 3199 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_2940 : checkBoxB6 2934820542225 5864141646608 153 3199 2940 MOD210_COP = true := by decide +kernel
theorem ok_t2_6_1_3150 : checkBoxB6 2934820542225 5864141646608 153 3199 3150 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 3199) :
    checkP6 2934820542225 5864141646608 153 3199 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_2310 _ hr
  · have hp_eq : 2520 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_2520 _ hr
  · have hp_eq : 2730 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_2730 _ hr
  · have hp_eq : 2940 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_2940 _ hr
  · have hp_eq : 3150 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_3150 _ hr

theorem ok_t2_7_1_0 : checkBoxB6 38152667048925 76233842527360 153 3199 0 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_210 : checkBoxB6 38152667048925 76233842527360 153 3199 210 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_420 : checkBoxB6 38152667048925 76233842527360 153 3199 420 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_630 : checkBoxB6 38152667048925 76233842527360 153 3199 630 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_840 : checkBoxB6 38152667048925 76233842527360 153 3199 840 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_1050 : checkBoxB6 38152667048925 76233842527360 153 3199 1050 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_1260 : checkBoxB6 38152667048925 76233842527360 153 3199 1260 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_1470 : checkBoxB6 38152667048925 76233842527360 153 3199 1470 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_1680 : checkBoxB6 38152667048925 76233842527360 153 3199 1680 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_1890 : checkBoxB6 38152667048925 76233842527360 153 3199 1890 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_2100 : checkBoxB6 38152667048925 76233842527360 153 3199 2100 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_2310 : checkBoxB6 38152667048925 76233842527360 153 3199 2310 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_2520 : checkBoxB6 38152667048925 76233842527360 153 3199 2520 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_2730 : checkBoxB6 38152667048925 76233842527360 153 3199 2730 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_2940 : checkBoxB6 38152667048925 76233842527360 153 3199 2940 MOD210_COP = true := by decide +kernel
theorem ok_t2_7_1_3150 : checkBoxB6 38152667048925 76233842527360 153 3199 3150 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 3199) :
    checkP6 38152667048925 76233842527360 153 3199 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_2310 _ hr
  · have hp_eq : 2520 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_2520 _ hr
  · have hp_eq : 2730 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_2730 _ hr
  · have hp_eq : 2940 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_2940 _ hr
  · have hp_eq : 3150 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_3150 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 956423325 1901163040 153 489 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_210 : checkBoxB6 956423325 1901163040 153 489 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_420 : checkBoxB6 956423325 1901163040 153 489 420 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 489) :
    checkP6 956423325 1901163040 153 489 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_420 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 4293384305925 8536222049600 153 507 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_210 : checkBoxB6 4293384305925 8536222049600 153 507 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_420 : checkBoxB6 4293384305925 8536222049600 153 507 420 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 507) :
    checkP6 4293384305925 8536222049600 153 507 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_420 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 161635541925 323197716800 153 13216 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_210 : checkBoxB6 161635541925 323197716800 153 13216 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_420 : checkBoxB6 161635541925 323197716800 153 13216 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_630 : checkBoxB6 161635541925 323197716800 153 13216 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_840 : checkBoxB6 161635541925 323197716800 153 13216 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1050 : checkBoxB6 161635541925 323197716800 153 13216 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1260 : checkBoxB6 161635541925 323197716800 153 13216 1260 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1470 : checkBoxB6 161635541925 323197716800 153 13216 1470 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1680 : checkBoxB6 161635541925 323197716800 153 13216 1680 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1890 : checkBoxB6 161635541925 323197716800 153 13216 1890 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2100 : checkBoxB6 161635541925 323197716800 153 13216 2100 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2310 : checkBoxB6 161635541925 323197716800 153 13216 2310 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2520 : checkBoxB6 161635541925 323197716800 153 13216 2520 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2730 : checkBoxB6 161635541925 323197716800 153 13216 2730 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2940 : checkBoxB6 161635541925 323197716800 153 13216 2940 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_3150 : checkBoxB6 161635541925 323197716800 153 13216 3150 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_3360 : checkBoxB6 161635541925 323197716800 153 13216 3360 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_3570 : checkBoxB6 161635541925 323197716800 153 13216 3570 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_3780 : checkBoxB6 161635541925 323197716800 153 13216 3780 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_3990 : checkBoxB6 161635541925 323197716800 153 13216 3990 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_4200 : checkBoxB6 161635541925 323197716800 153 13216 4200 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_4410 : checkBoxB6 161635541925 323197716800 153 13216 4410 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_4620 : checkBoxB6 161635541925 323197716800 153 13216 4620 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_4830 : checkBoxB6 161635541925 323197716800 153 13216 4830 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_5040 : checkBoxB6 161635541925 323197716800 153 13216 5040 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_5250 : checkBoxB6 161635541925 323197716800 153 13216 5250 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_5460 : checkBoxB6 161635541925 323197716800 153 13216 5460 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_5670 : checkBoxB6 161635541925 323197716800 153 13216 5670 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_5880 : checkBoxB6 161635541925 323197716800 153 13216 5880 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_6090 : checkBoxB6 161635541925 323197716800 153 13216 6090 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_6300 : checkBoxB6 161635541925 323197716800 153 13216 6300 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_6510 : checkBoxB6 161635541925 323197716800 153 13216 6510 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_6720 : checkBoxB6 161635541925 323197716800 153 13216 6720 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_6930 : checkBoxB6 161635541925 323197716800 153 13216 6930 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_7140 : checkBoxB6 161635541925 323197716800 153 13216 7140 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_7350 : checkBoxB6 161635541925 323197716800 153 13216 7350 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_7560 : checkBoxB6 161635541925 323197716800 153 13216 7560 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_7770 : checkBoxB6 161635541925 323197716800 153 13216 7770 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_7980 : checkBoxB6 161635541925 323197716800 153 13216 7980 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_8190 : checkBoxB6 161635541925 323197716800 153 13216 8190 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_8400 : checkBoxB6 161635541925 323197716800 153 13216 8400 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_8610 : checkBoxB6 161635541925 323197716800 153 13216 8610 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_8820 : checkBoxB6 161635541925 323197716800 153 13216 8820 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_9030 : checkBoxB6 161635541925 323197716800 153 13216 9030 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_9240 : checkBoxB6 161635541925 323197716800 153 13216 9240 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_9450 : checkBoxB6 161635541925 323197716800 153 13216 9450 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_9660 : checkBoxB6 161635541925 323197716800 153 13216 9660 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_9870 : checkBoxB6 161635541925 323197716800 153 13216 9870 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_10080 : checkBoxB6 161635541925 323197716800 153 13216 10080 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_10290 : checkBoxB6 161635541925 323197716800 153 13216 10290 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_10500 : checkBoxB6 161635541925 323197716800 153 13216 10500 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_10710 : checkBoxB6 161635541925 323197716800 153 13216 10710 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_10920 : checkBoxB6 161635541925 323197716800 153 13216 10920 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_11130 : checkBoxB6 161635541925 323197716800 153 13216 11130 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_11340 : checkBoxB6 161635541925 323197716800 153 13216 11340 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_11550 : checkBoxB6 161635541925 323197716800 153 13216 11550 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_11760 : checkBoxB6 161635541925 323197716800 153 13216 11760 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_11970 : checkBoxB6 161635541925 323197716800 153 13216 11970 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_12180 : checkBoxB6 161635541925 323197716800 153 13216 12180 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_12390 : checkBoxB6 161635541925 323197716800 153 13216 12390 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_12600 : checkBoxB6 161635541925 323197716800 153 13216 12600 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_12810 : checkBoxB6 161635541925 323197716800 153 13216 12810 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_13020 : checkBoxB6 161635541925 323197716800 153 13216 13020 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 13216) :
    checkP6 161635541925 323197716800 153 13216 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 31
  · by_cases hlt1 : p6 / 210 < 15
    · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 0 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr
      · have hp_eq : 210 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_210 _ hr
      · have hp_eq : 420 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_420 _ hr
      · have hp_eq : 630 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_630 _ hr
      · have hp_eq : 840 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_840 _ hr
      · have hp_eq : 1050 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1050 _ hr
      · have hp_eq : 1260 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1260 _ hr
      · have hp_eq : 1470 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1470 _ hr
      · have hp_eq : 1680 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1680 _ hr
      · have hp_eq : 1890 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1890 _ hr
      · have hp_eq : 2100 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_2100 _ hr
      · have hp_eq : 2310 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_2310 _ hr
      · have hp_eq : 2520 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_2520 _ hr
      · have hp_eq : 2730 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_2730 _ hr
      · have hp_eq : 2940 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_2940 _ hr
    · have hq : p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 ∨ p6 / 210 = 20 ∨ p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 ∨ p6 / 210 = 27 ∨ p6 / 210 = 28 ∨ p6 / 210 = 29 ∨ p6 / 210 = 30 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 3150 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3150 _ hr
      · have hp_eq : 3360 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3360 _ hr
      · have hp_eq : 3570 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3570 _ hr
      · have hp_eq : 3780 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3780 _ hr
      · have hp_eq : 3990 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3990 _ hr
      · have hp_eq : 4200 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_4200 _ hr
      · have hp_eq : 4410 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_4410 _ hr
      · have hp_eq : 4620 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_4620 _ hr
      · have hp_eq : 4830 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_4830 _ hr
      · have hp_eq : 5040 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_5040 _ hr
      · have hp_eq : 5250 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_5250 _ hr
      · have hp_eq : 5460 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_5460 _ hr
      · have hp_eq : 5670 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_5670 _ hr
      · have hp_eq : 5880 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_5880 _ hr
      · have hp_eq : 6090 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_6090 _ hr
      · have hp_eq : 6300 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_6300 _ hr
  · by_cases hlt1 : p6 / 210 < 47
    · have hq : p6 / 210 = 31 ∨ p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 ∨ p6 / 210 = 37 ∨ p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 ∨ p6 / 210 = 43 ∨ p6 / 210 = 44 ∨ p6 / 210 = 45 ∨ p6 / 210 = 46 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 6510 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_6510 _ hr
      · have hp_eq : 6720 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_6720 _ hr
      · have hp_eq : 6930 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_6930 _ hr
      · have hp_eq : 7140 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_7140 _ hr
      · have hp_eq : 7350 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_7350 _ hr
      · have hp_eq : 7560 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_7560 _ hr
      · have hp_eq : 7770 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_7770 _ hr
      · have hp_eq : 7980 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_7980 _ hr
      · have hp_eq : 8190 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_8190 _ hr
      · have hp_eq : 8400 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_8400 _ hr
      · have hp_eq : 8610 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_8610 _ hr
      · have hp_eq : 8820 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_8820 _ hr
      · have hp_eq : 9030 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_9030 _ hr
      · have hp_eq : 9240 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_9240 _ hr
      · have hp_eq : 9450 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_9450 _ hr
      · have hp_eq : 9660 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_9660 _ hr
    · have hq : p6 / 210 = 47 ∨ p6 / 210 = 48 ∨ p6 / 210 = 49 ∨ p6 / 210 = 50 ∨ p6 / 210 = 51 ∨ p6 / 210 = 52 ∨ p6 / 210 = 53 ∨ p6 / 210 = 54 ∨ p6 / 210 = 55 ∨ p6 / 210 = 56 ∨ p6 / 210 = 57 ∨ p6 / 210 = 58 ∨ p6 / 210 = 59 ∨ p6 / 210 = 60 ∨ p6 / 210 = 61 ∨ p6 / 210 = 62 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 9870 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_9870 _ hr
      · have hp_eq : 10080 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_10080 _ hr
      · have hp_eq : 10290 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_10290 _ hr
      · have hp_eq : 10500 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_10500 _ hr
      · have hp_eq : 10710 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_10710 _ hr
      · have hp_eq : 10920 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_10920 _ hr
      · have hp_eq : 11130 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_11130 _ hr
      · have hp_eq : 11340 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_11340 _ hr
      · have hp_eq : 11550 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_11550 _ hr
      · have hp_eq : 11760 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_11760 _ hr
      · have hp_eq : 11970 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_11970 _ hr
      · have hp_eq : 12180 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_12180 _ hr
      · have hp_eq : 12390 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_12390 _ hr
      · have hp_eq : 12600 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_12600 _ hr
      · have hp_eq : 12810 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_12810 _ hr
      · have hp_eq : 13020 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_13020 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 2101262045025 4201706115760 153 15411 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_210 : checkBoxB6 2101262045025 4201706115760 153 15411 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_420 : checkBoxB6 2101262045025 4201706115760 153 15411 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_630 : checkBoxB6 2101262045025 4201706115760 153 15411 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_840 : checkBoxB6 2101262045025 4201706115760 153 15411 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1050 : checkBoxB6 2101262045025 4201706115760 153 15411 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1260 : checkBoxB6 2101262045025 4201706115760 153 15411 1260 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1470 : checkBoxB6 2101262045025 4201706115760 153 15411 1470 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1680 : checkBoxB6 2101262045025 4201706115760 153 15411 1680 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1890 : checkBoxB6 2101262045025 4201706115760 153 15411 1890 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2100 : checkBoxB6 2101262045025 4201706115760 153 15411 2100 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2310 : checkBoxB6 2101262045025 4201706115760 153 15411 2310 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2520 : checkBoxB6 2101262045025 4201706115760 153 15411 2520 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2730 : checkBoxB6 2101262045025 4201706115760 153 15411 2730 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2940 : checkBoxB6 2101262045025 4201706115760 153 15411 2940 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_3150 : checkBoxB6 2101262045025 4201706115760 153 15411 3150 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_3360 : checkBoxB6 2101262045025 4201706115760 153 15411 3360 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_3570 : checkBoxB6 2101262045025 4201706115760 153 15411 3570 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_3780 : checkBoxB6 2101262045025 4201706115760 153 15411 3780 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_3990 : checkBoxB6 2101262045025 4201706115760 153 15411 3990 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_4200 : checkBoxB6 2101262045025 4201706115760 153 15411 4200 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_4410 : checkBoxB6 2101262045025 4201706115760 153 15411 4410 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_4620 : checkBoxB6 2101262045025 4201706115760 153 15411 4620 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_4830 : checkBoxB6 2101262045025 4201706115760 153 15411 4830 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_5040 : checkBoxB6 2101262045025 4201706115760 153 15411 5040 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_5250 : checkBoxB6 2101262045025 4201706115760 153 15411 5250 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_5460 : checkBoxB6 2101262045025 4201706115760 153 15411 5460 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_5670 : checkBoxB6 2101262045025 4201706115760 153 15411 5670 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_5880 : checkBoxB6 2101262045025 4201706115760 153 15411 5880 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_6090 : checkBoxB6 2101262045025 4201706115760 153 15411 6090 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_6300 : checkBoxB6 2101262045025 4201706115760 153 15411 6300 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_6510 : checkBoxB6 2101262045025 4201706115760 153 15411 6510 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_6720 : checkBoxB6 2101262045025 4201706115760 153 15411 6720 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_6930 : checkBoxB6 2101262045025 4201706115760 153 15411 6930 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_7140 : checkBoxB6 2101262045025 4201706115760 153 15411 7140 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_7350 : checkBoxB6 2101262045025 4201706115760 153 15411 7350 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_7560 : checkBoxB6 2101262045025 4201706115760 153 15411 7560 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_7770 : checkBoxB6 2101262045025 4201706115760 153 15411 7770 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_7980 : checkBoxB6 2101262045025 4201706115760 153 15411 7980 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_8190 : checkBoxB6 2101262045025 4201706115760 153 15411 8190 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_8400 : checkBoxB6 2101262045025 4201706115760 153 15411 8400 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_8610 : checkBoxB6 2101262045025 4201706115760 153 15411 8610 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_8820 : checkBoxB6 2101262045025 4201706115760 153 15411 8820 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_9030 : checkBoxB6 2101262045025 4201706115760 153 15411 9030 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_9240 : checkBoxB6 2101262045025 4201706115760 153 15411 9240 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_9450 : checkBoxB6 2101262045025 4201706115760 153 15411 9450 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_9660 : checkBoxB6 2101262045025 4201706115760 153 15411 9660 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_9870 : checkBoxB6 2101262045025 4201706115760 153 15411 9870 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_10080 : checkBoxB6 2101262045025 4201706115760 153 15411 10080 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_10290 : checkBoxB6 2101262045025 4201706115760 153 15411 10290 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_10500 : checkBoxB6 2101262045025 4201706115760 153 15411 10500 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_10710 : checkBoxB6 2101262045025 4201706115760 153 15411 10710 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_10920 : checkBoxB6 2101262045025 4201706115760 153 15411 10920 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_11130 : checkBoxB6 2101262045025 4201706115760 153 15411 11130 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_11340 : checkBoxB6 2101262045025 4201706115760 153 15411 11340 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_11550 : checkBoxB6 2101262045025 4201706115760 153 15411 11550 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_11760 : checkBoxB6 2101262045025 4201706115760 153 15411 11760 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_11970 : checkBoxB6 2101262045025 4201706115760 153 15411 11970 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_12180 : checkBoxB6 2101262045025 4201706115760 153 15411 12180 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_12390 : checkBoxB6 2101262045025 4201706115760 153 15411 12390 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_12600 : checkBoxB6 2101262045025 4201706115760 153 15411 12600 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_12810 : checkBoxB6 2101262045025 4201706115760 153 15411 12810 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_13020 : checkBoxB6 2101262045025 4201706115760 153 15411 13020 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_13230 : checkBoxB6 2101262045025 4201706115760 153 15411 13230 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_13440 : checkBoxB6 2101262045025 4201706115760 153 15411 13440 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_13650 : checkBoxB6 2101262045025 4201706115760 153 15411 13650 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_13860 : checkBoxB6 2101262045025 4201706115760 153 15411 13860 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_14070 : checkBoxB6 2101262045025 4201706115760 153 15411 14070 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_14280 : checkBoxB6 2101262045025 4201706115760 153 15411 14280 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_14490 : checkBoxB6 2101262045025 4201706115760 153 15411 14490 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_14700 : checkBoxB6 2101262045025 4201706115760 153 15411 14700 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_14910 : checkBoxB6 2101262045025 4201706115760 153 15411 14910 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_15120 : checkBoxB6 2101262045025 4201706115760 153 15411 15120 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_15330 : checkBoxB6 2101262045025 4201706115760 153 15411 15330 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 15411) :
    checkP6 2101262045025 4201706115760 153 15411 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 37
  · by_cases hlt1 : p6 / 210 < 18
    · by_cases hlt2 : p6 / 210 < 9
      · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 0 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr
        · have hp_eq : 210 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_210 _ hr
        · have hp_eq : 420 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_420 _ hr
        · have hp_eq : 630 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_630 _ hr
        · have hp_eq : 840 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_840 _ hr
        · have hp_eq : 1050 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1050 _ hr
        · have hp_eq : 1260 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1260 _ hr
        · have hp_eq : 1470 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1470 _ hr
        · have hp_eq : 1680 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1680 _ hr
      · have hq : p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 1890 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1890 _ hr
        · have hp_eq : 2100 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2100 _ hr
        · have hp_eq : 2310 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2310 _ hr
        · have hp_eq : 2520 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2520 _ hr
        · have hp_eq : 2730 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2730 _ hr
        · have hp_eq : 2940 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2940 _ hr
        · have hp_eq : 3150 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_3150 _ hr
        · have hp_eq : 3360 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_3360 _ hr
        · have hp_eq : 3570 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_3570 _ hr
    · by_cases hlt2 : p6 / 210 < 27
      · have hq : p6 / 210 = 18 ∨ p6 / 210 = 19 ∨ p6 / 210 = 20 ∨ p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 3780 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_3780 _ hr
        · have hp_eq : 3990 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_3990 _ hr
        · have hp_eq : 4200 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_4200 _ hr
        · have hp_eq : 4410 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_4410 _ hr
        · have hp_eq : 4620 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_4620 _ hr
        · have hp_eq : 4830 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_4830 _ hr
        · have hp_eq : 5040 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_5040 _ hr
        · have hp_eq : 5250 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_5250 _ hr
        · have hp_eq : 5460 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_5460 _ hr
      · have hq : p6 / 210 = 27 ∨ p6 / 210 = 28 ∨ p6 / 210 = 29 ∨ p6 / 210 = 30 ∨ p6 / 210 = 31 ∨ p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 5670 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_5670 _ hr
        · have hp_eq : 5880 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_5880 _ hr
        · have hp_eq : 6090 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_6090 _ hr
        · have hp_eq : 6300 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_6300 _ hr
        · have hp_eq : 6510 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_6510 _ hr
        · have hp_eq : 6720 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_6720 _ hr
        · have hp_eq : 6930 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_6930 _ hr
        · have hp_eq : 7140 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_7140 _ hr
        · have hp_eq : 7350 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_7350 _ hr
        · have hp_eq : 7560 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_7560 _ hr
  · by_cases hlt1 : p6 / 210 < 55
    · by_cases hlt2 : p6 / 210 < 46
      · have hq : p6 / 210 = 37 ∨ p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 ∨ p6 / 210 = 43 ∨ p6 / 210 = 44 ∨ p6 / 210 = 45 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 7770 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_7770 _ hr
        · have hp_eq : 7980 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_7980 _ hr
        · have hp_eq : 8190 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_8190 _ hr
        · have hp_eq : 8400 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_8400 _ hr
        · have hp_eq : 8610 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_8610 _ hr
        · have hp_eq : 8820 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_8820 _ hr
        · have hp_eq : 9030 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_9030 _ hr
        · have hp_eq : 9240 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_9240 _ hr
        · have hp_eq : 9450 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_9450 _ hr
      · have hq : p6 / 210 = 46 ∨ p6 / 210 = 47 ∨ p6 / 210 = 48 ∨ p6 / 210 = 49 ∨ p6 / 210 = 50 ∨ p6 / 210 = 51 ∨ p6 / 210 = 52 ∨ p6 / 210 = 53 ∨ p6 / 210 = 54 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 9660 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_9660 _ hr
        · have hp_eq : 9870 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_9870 _ hr
        · have hp_eq : 10080 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_10080 _ hr
        · have hp_eq : 10290 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_10290 _ hr
        · have hp_eq : 10500 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_10500 _ hr
        · have hp_eq : 10710 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_10710 _ hr
        · have hp_eq : 10920 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_10920 _ hr
        · have hp_eq : 11130 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_11130 _ hr
        · have hp_eq : 11340 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_11340 _ hr
    · by_cases hlt2 : p6 / 210 < 64
      · have hq : p6 / 210 = 55 ∨ p6 / 210 = 56 ∨ p6 / 210 = 57 ∨ p6 / 210 = 58 ∨ p6 / 210 = 59 ∨ p6 / 210 = 60 ∨ p6 / 210 = 61 ∨ p6 / 210 = 62 ∨ p6 / 210 = 63 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 11550 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_11550 _ hr
        · have hp_eq : 11760 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_11760 _ hr
        · have hp_eq : 11970 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_11970 _ hr
        · have hp_eq : 12180 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_12180 _ hr
        · have hp_eq : 12390 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_12390 _ hr
        · have hp_eq : 12600 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_12600 _ hr
        · have hp_eq : 12810 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_12810 _ hr
        · have hp_eq : 13020 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_13020 _ hr
        · have hp_eq : 13230 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_13230 _ hr
      · have hq : p6 / 210 = 64 ∨ p6 / 210 = 65 ∨ p6 / 210 = 66 ∨ p6 / 210 = 67 ∨ p6 / 210 = 68 ∨ p6 / 210 = 69 ∨ p6 / 210 = 70 ∨ p6 / 210 = 71 ∨ p6 / 210 = 72 ∨ p6 / 210 = 73 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 13440 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_13440 _ hr
        · have hp_eq : 13650 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_13650 _ hr
        · have hp_eq : 13860 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_13860 _ hr
        · have hp_eq : 14070 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_14070 _ hr
        · have hp_eq : 14280 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_14280 _ hr
        · have hp_eq : 14490 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_14490 _ hr
        · have hp_eq : 14700 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_14700 _ hr
        · have hp_eq : 14910 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_14910 _ hr
        · have hp_eq : 15120 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_15120 _ hr
        · have hp_eq : 15330 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_15330 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 115727222325 230042144416 153 489 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_210 : checkBoxB6 115727222325 230042144416 153 489 210 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_420 : checkBoxB6 115727222325 230042144416 153 489 420 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 489) :
    checkP6 115727222325 230042144416 153 489 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_420 _ hr

theorem ok_t6_3_1_0 : checkBoxB6 19557900572925 39107164550720 153 13585 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_210 : checkBoxB6 19557900572925 39107164550720 153 13585 210 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_420 : checkBoxB6 19557900572925 39107164550720 153 13585 420 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_630 : checkBoxB6 19557900572925 39107164550720 153 13585 630 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_840 : checkBoxB6 19557900572925 39107164550720 153 13585 840 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_1050 : checkBoxB6 19557900572925 39107164550720 153 13585 1050 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_1260 : checkBoxB6 19557900572925 39107164550720 153 13585 1260 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_1470 : checkBoxB6 19557900572925 39107164550720 153 13585 1470 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_1680 : checkBoxB6 19557900572925 39107164550720 153 13585 1680 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_1890 : checkBoxB6 19557900572925 39107164550720 153 13585 1890 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_2100 : checkBoxB6 19557900572925 39107164550720 153 13585 2100 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_2310 : checkBoxB6 19557900572925 39107164550720 153 13585 2310 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_2520 : checkBoxB6 19557900572925 39107164550720 153 13585 2520 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_2730 : checkBoxB6 19557900572925 39107164550720 153 13585 2730 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_2940 : checkBoxB6 19557900572925 39107164550720 153 13585 2940 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_3150 : checkBoxB6 19557900572925 39107164550720 153 13585 3150 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_3360 : checkBoxB6 19557900572925 39107164550720 153 13585 3360 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_3570 : checkBoxB6 19557900572925 39107164550720 153 13585 3570 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_3780 : checkBoxB6 19557900572925 39107164550720 153 13585 3780 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_3990 : checkBoxB6 19557900572925 39107164550720 153 13585 3990 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_4200 : checkBoxB6 19557900572925 39107164550720 153 13585 4200 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_4410 : checkBoxB6 19557900572925 39107164550720 153 13585 4410 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_4620 : checkBoxB6 19557900572925 39107164550720 153 13585 4620 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_4830 : checkBoxB6 19557900572925 39107164550720 153 13585 4830 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_5040 : checkBoxB6 19557900572925 39107164550720 153 13585 5040 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_5250 : checkBoxB6 19557900572925 39107164550720 153 13585 5250 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_5460 : checkBoxB6 19557900572925 39107164550720 153 13585 5460 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_5670 : checkBoxB6 19557900572925 39107164550720 153 13585 5670 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_5880 : checkBoxB6 19557900572925 39107164550720 153 13585 5880 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_6090 : checkBoxB6 19557900572925 39107164550720 153 13585 6090 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_6300 : checkBoxB6 19557900572925 39107164550720 153 13585 6300 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_6510 : checkBoxB6 19557900572925 39107164550720 153 13585 6510 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_6720 : checkBoxB6 19557900572925 39107164550720 153 13585 6720 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_6930 : checkBoxB6 19557900572925 39107164550720 153 13585 6930 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_7140 : checkBoxB6 19557900572925 39107164550720 153 13585 7140 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_7350 : checkBoxB6 19557900572925 39107164550720 153 13585 7350 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_7560 : checkBoxB6 19557900572925 39107164550720 153 13585 7560 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_7770 : checkBoxB6 19557900572925 39107164550720 153 13585 7770 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_7980 : checkBoxB6 19557900572925 39107164550720 153 13585 7980 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_8190 : checkBoxB6 19557900572925 39107164550720 153 13585 8190 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_8400 : checkBoxB6 19557900572925 39107164550720 153 13585 8400 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_8610 : checkBoxB6 19557900572925 39107164550720 153 13585 8610 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_8820 : checkBoxB6 19557900572925 39107164550720 153 13585 8820 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_9030 : checkBoxB6 19557900572925 39107164550720 153 13585 9030 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_9240 : checkBoxB6 19557900572925 39107164550720 153 13585 9240 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_9450 : checkBoxB6 19557900572925 39107164550720 153 13585 9450 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_9660 : checkBoxB6 19557900572925 39107164550720 153 13585 9660 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_9870 : checkBoxB6 19557900572925 39107164550720 153 13585 9870 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_10080 : checkBoxB6 19557900572925 39107164550720 153 13585 10080 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_10290 : checkBoxB6 19557900572925 39107164550720 153 13585 10290 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_10500 : checkBoxB6 19557900572925 39107164550720 153 13585 10500 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_10710 : checkBoxB6 19557900572925 39107164550720 153 13585 10710 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_10920 : checkBoxB6 19557900572925 39107164550720 153 13585 10920 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_11130 : checkBoxB6 19557900572925 39107164550720 153 13585 11130 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_11340 : checkBoxB6 19557900572925 39107164550720 153 13585 11340 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_11550 : checkBoxB6 19557900572925 39107164550720 153 13585 11550 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_11760 : checkBoxB6 19557900572925 39107164550720 153 13585 11760 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_11970 : checkBoxB6 19557900572925 39107164550720 153 13585 11970 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_12180 : checkBoxB6 19557900572925 39107164550720 153 13585 12180 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_12390 : checkBoxB6 19557900572925 39107164550720 153 13585 12390 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_12600 : checkBoxB6 19557900572925 39107164550720 153 13585 12600 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_12810 : checkBoxB6 19557900572925 39107164550720 153 13585 12810 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_13020 : checkBoxB6 19557900572925 39107164550720 153 13585 13020 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_13230 : checkBoxB6 19557900572925 39107164550720 153 13585 13230 MOD210_COP = true := by decide +kernel
theorem ok_t6_3_1_13440 : checkBoxB6 19557900572925 39107164550720 153 13585 13440 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 13585) :
    checkP6 19557900572925 39107164550720 153 13585 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 32
  · by_cases hlt1 : p6 / 210 < 16
    · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 0 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_0 _ hr
      · have hp_eq : 210 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_210 _ hr
      · have hp_eq : 420 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_420 _ hr
      · have hp_eq : 630 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_630 _ hr
      · have hp_eq : 840 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_840 _ hr
      · have hp_eq : 1050 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1050 _ hr
      · have hp_eq : 1260 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1260 _ hr
      · have hp_eq : 1470 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1470 _ hr
      · have hp_eq : 1680 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1680 _ hr
      · have hp_eq : 1890 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1890 _ hr
      · have hp_eq : 2100 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_2100 _ hr
      · have hp_eq : 2310 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_2310 _ hr
      · have hp_eq : 2520 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_2520 _ hr
      · have hp_eq : 2730 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_2730 _ hr
      · have hp_eq : 2940 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_2940 _ hr
      · have hp_eq : 3150 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_3150 _ hr
    · have hq : p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 ∨ p6 / 210 = 20 ∨ p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 ∨ p6 / 210 = 27 ∨ p6 / 210 = 28 ∨ p6 / 210 = 29 ∨ p6 / 210 = 30 ∨ p6 / 210 = 31 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 3360 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_3360 _ hr
      · have hp_eq : 3570 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_3570 _ hr
      · have hp_eq : 3780 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_3780 _ hr
      · have hp_eq : 3990 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_3990 _ hr
      · have hp_eq : 4200 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_4200 _ hr
      · have hp_eq : 4410 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_4410 _ hr
      · have hp_eq : 4620 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_4620 _ hr
      · have hp_eq : 4830 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_4830 _ hr
      · have hp_eq : 5040 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_5040 _ hr
      · have hp_eq : 5250 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_5250 _ hr
      · have hp_eq : 5460 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_5460 _ hr
      · have hp_eq : 5670 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_5670 _ hr
      · have hp_eq : 5880 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_5880 _ hr
      · have hp_eq : 6090 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_6090 _ hr
      · have hp_eq : 6300 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_6300 _ hr
      · have hp_eq : 6510 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_6510 _ hr
  · by_cases hlt1 : p6 / 210 < 48
    · have hq : p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 ∨ p6 / 210 = 37 ∨ p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 ∨ p6 / 210 = 43 ∨ p6 / 210 = 44 ∨ p6 / 210 = 45 ∨ p6 / 210 = 46 ∨ p6 / 210 = 47 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 6720 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_6720 _ hr
      · have hp_eq : 6930 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_6930 _ hr
      · have hp_eq : 7140 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_7140 _ hr
      · have hp_eq : 7350 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_7350 _ hr
      · have hp_eq : 7560 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_7560 _ hr
      · have hp_eq : 7770 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_7770 _ hr
      · have hp_eq : 7980 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_7980 _ hr
      · have hp_eq : 8190 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_8190 _ hr
      · have hp_eq : 8400 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_8400 _ hr
      · have hp_eq : 8610 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_8610 _ hr
      · have hp_eq : 8820 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_8820 _ hr
      · have hp_eq : 9030 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_9030 _ hr
      · have hp_eq : 9240 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_9240 _ hr
      · have hp_eq : 9450 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_9450 _ hr
      · have hp_eq : 9660 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_9660 _ hr
      · have hp_eq : 9870 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_9870 _ hr
    · by_cases hlt2 : p6 / 210 < 56
      · have hq : p6 / 210 = 48 ∨ p6 / 210 = 49 ∨ p6 / 210 = 50 ∨ p6 / 210 = 51 ∨ p6 / 210 = 52 ∨ p6 / 210 = 53 ∨ p6 / 210 = 54 ∨ p6 / 210 = 55 := by omega
        rcases hq with h|h|h|h|h|h|h|h
        · have hp_eq : 10080 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_10080 _ hr
        · have hp_eq : 10290 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_10290 _ hr
        · have hp_eq : 10500 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_10500 _ hr
        · have hp_eq : 10710 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_10710 _ hr
        · have hp_eq : 10920 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_10920 _ hr
        · have hp_eq : 11130 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_11130 _ hr
        · have hp_eq : 11340 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_11340 _ hr
        · have hp_eq : 11550 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_11550 _ hr
      · have hq : p6 / 210 = 56 ∨ p6 / 210 = 57 ∨ p6 / 210 = 58 ∨ p6 / 210 = 59 ∨ p6 / 210 = 60 ∨ p6 / 210 = 61 ∨ p6 / 210 = 62 ∨ p6 / 210 = 63 ∨ p6 / 210 = 64 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 11760 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_11760 _ hr
        · have hp_eq : 11970 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_11970 _ hr
        · have hp_eq : 12180 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_12180 _ hr
        · have hp_eq : 12390 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_12390 _ hr
        · have hp_eq : 12600 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_12600 _ hr
        · have hp_eq : 12810 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_12810 _ hr
        · have hp_eq : 13020 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_13020 _ hr
        · have hp_eq : 13230 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_13230 _ hr
        · have hp_eq : 13440 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_13440 _ hr

theorem ok_t6_4_1_0 : checkBoxB6 254252707448025 508409570741104 153 15914 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_210 : checkBoxB6 254252707448025 508409570741104 153 15914 210 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_420 : checkBoxB6 254252707448025 508409570741104 153 15914 420 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_630 : checkBoxB6 254252707448025 508409570741104 153 15914 630 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_840 : checkBoxB6 254252707448025 508409570741104 153 15914 840 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_1050 : checkBoxB6 254252707448025 508409570741104 153 15914 1050 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_1260 : checkBoxB6 254252707448025 508409570741104 153 15914 1260 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_1470 : checkBoxB6 254252707448025 508409570741104 153 15914 1470 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_1680 : checkBoxB6 254252707448025 508409570741104 153 15914 1680 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_1890 : checkBoxB6 254252707448025 508409570741104 153 15914 1890 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_2100 : checkBoxB6 254252707448025 508409570741104 153 15914 2100 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_2310 : checkBoxB6 254252707448025 508409570741104 153 15914 2310 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_2520 : checkBoxB6 254252707448025 508409570741104 153 15914 2520 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_2730 : checkBoxB6 254252707448025 508409570741104 153 15914 2730 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_2940 : checkBoxB6 254252707448025 508409570741104 153 15914 2940 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_3150 : checkBoxB6 254252707448025 508409570741104 153 15914 3150 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_3360 : checkBoxB6 254252707448025 508409570741104 153 15914 3360 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_3570 : checkBoxB6 254252707448025 508409570741104 153 15914 3570 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_3780 : checkBoxB6 254252707448025 508409570741104 153 15914 3780 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_3990 : checkBoxB6 254252707448025 508409570741104 153 15914 3990 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_4200 : checkBoxB6 254252707448025 508409570741104 153 15914 4200 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_4410 : checkBoxB6 254252707448025 508409570741104 153 15914 4410 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_4620 : checkBoxB6 254252707448025 508409570741104 153 15914 4620 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_4830 : checkBoxB6 254252707448025 508409570741104 153 15914 4830 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_5040 : checkBoxB6 254252707448025 508409570741104 153 15914 5040 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_5250 : checkBoxB6 254252707448025 508409570741104 153 15914 5250 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_5460 : checkBoxB6 254252707448025 508409570741104 153 15914 5460 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_5670 : checkBoxB6 254252707448025 508409570741104 153 15914 5670 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_5880 : checkBoxB6 254252707448025 508409570741104 153 15914 5880 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_6090 : checkBoxB6 254252707448025 508409570741104 153 15914 6090 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_6300 : checkBoxB6 254252707448025 508409570741104 153 15914 6300 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_6510 : checkBoxB6 254252707448025 508409570741104 153 15914 6510 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_6720 : checkBoxB6 254252707448025 508409570741104 153 15914 6720 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_6930 : checkBoxB6 254252707448025 508409570741104 153 15914 6930 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_7140 : checkBoxB6 254252707448025 508409570741104 153 15914 7140 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_7350 : checkBoxB6 254252707448025 508409570741104 153 15914 7350 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_7560 : checkBoxB6 254252707448025 508409570741104 153 15914 7560 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_7770 : checkBoxB6 254252707448025 508409570741104 153 15914 7770 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_7980 : checkBoxB6 254252707448025 508409570741104 153 15914 7980 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_8190 : checkBoxB6 254252707448025 508409570741104 153 15914 8190 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_8400 : checkBoxB6 254252707448025 508409570741104 153 15914 8400 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_8610 : checkBoxB6 254252707448025 508409570741104 153 15914 8610 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_8820 : checkBoxB6 254252707448025 508409570741104 153 15914 8820 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_9030 : checkBoxB6 254252707448025 508409570741104 153 15914 9030 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_9240 : checkBoxB6 254252707448025 508409570741104 153 15914 9240 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_9450 : checkBoxB6 254252707448025 508409570741104 153 15914 9450 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_9660 : checkBoxB6 254252707448025 508409570741104 153 15914 9660 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_9870 : checkBoxB6 254252707448025 508409570741104 153 15914 9870 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_10080 : checkBoxB6 254252707448025 508409570741104 153 15914 10080 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_10290 : checkBoxB6 254252707448025 508409570741104 153 15914 10290 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_10500 : checkBoxB6 254252707448025 508409570741104 153 15914 10500 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_10710 : checkBoxB6 254252707448025 508409570741104 153 15914 10710 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_10920 : checkBoxB6 254252707448025 508409570741104 153 15914 10920 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_11130 : checkBoxB6 254252707448025 508409570741104 153 15914 11130 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_11340 : checkBoxB6 254252707448025 508409570741104 153 15914 11340 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_11550 : checkBoxB6 254252707448025 508409570741104 153 15914 11550 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_11760 : checkBoxB6 254252707448025 508409570741104 153 15914 11760 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_11970 : checkBoxB6 254252707448025 508409570741104 153 15914 11970 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_12180 : checkBoxB6 254252707448025 508409570741104 153 15914 12180 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_12390 : checkBoxB6 254252707448025 508409570741104 153 15914 12390 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_12600 : checkBoxB6 254252707448025 508409570741104 153 15914 12600 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_12810 : checkBoxB6 254252707448025 508409570741104 153 15914 12810 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_13020 : checkBoxB6 254252707448025 508409570741104 153 15914 13020 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_13230 : checkBoxB6 254252707448025 508409570741104 153 15914 13230 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_13440 : checkBoxB6 254252707448025 508409570741104 153 15914 13440 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_13650 : checkBoxB6 254252707448025 508409570741104 153 15914 13650 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_13860 : checkBoxB6 254252707448025 508409570741104 153 15914 13860 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_14070 : checkBoxB6 254252707448025 508409570741104 153 15914 14070 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_14280 : checkBoxB6 254252707448025 508409570741104 153 15914 14280 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_14490 : checkBoxB6 254252707448025 508409570741104 153 15914 14490 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_14700 : checkBoxB6 254252707448025 508409570741104 153 15914 14700 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_14910 : checkBoxB6 254252707448025 508409570741104 153 15914 14910 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_15120 : checkBoxB6 254252707448025 508409570741104 153 15914 15120 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_15330 : checkBoxB6 254252707448025 508409570741104 153 15914 15330 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_15540 : checkBoxB6 254252707448025 508409570741104 153 15914 15540 MOD210_COP = true := by decide +kernel
theorem ok_t6_4_1_15750 : checkBoxB6 254252707448025 508409570741104 153 15914 15750 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 15914) :
    checkP6 254252707448025 508409570741104 153 15914 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 38
  · by_cases hlt1 : p6 / 210 < 19
    · by_cases hlt2 : p6 / 210 < 9
      · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 0 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_0 _ hr
        · have hp_eq : 210 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_210 _ hr
        · have hp_eq : 420 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_420 _ hr
        · have hp_eq : 630 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_630 _ hr
        · have hp_eq : 840 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_840 _ hr
        · have hp_eq : 1050 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1050 _ hr
        · have hp_eq : 1260 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1260 _ hr
        · have hp_eq : 1470 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1470 _ hr
        · have hp_eq : 1680 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1680 _ hr
      · have hq : p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 1890 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1890 _ hr
        · have hp_eq : 2100 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_2100 _ hr
        · have hp_eq : 2310 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_2310 _ hr
        · have hp_eq : 2520 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_2520 _ hr
        · have hp_eq : 2730 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_2730 _ hr
        · have hp_eq : 2940 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_2940 _ hr
        · have hp_eq : 3150 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_3150 _ hr
        · have hp_eq : 3360 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_3360 _ hr
        · have hp_eq : 3570 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_3570 _ hr
        · have hp_eq : 3780 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_3780 _ hr
    · by_cases hlt2 : p6 / 210 < 28
      · have hq : p6 / 210 = 19 ∨ p6 / 210 = 20 ∨ p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 ∨ p6 / 210 = 27 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 3990 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_3990 _ hr
        · have hp_eq : 4200 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_4200 _ hr
        · have hp_eq : 4410 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_4410 _ hr
        · have hp_eq : 4620 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_4620 _ hr
        · have hp_eq : 4830 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_4830 _ hr
        · have hp_eq : 5040 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_5040 _ hr
        · have hp_eq : 5250 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_5250 _ hr
        · have hp_eq : 5460 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_5460 _ hr
        · have hp_eq : 5670 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_5670 _ hr
      · have hq : p6 / 210 = 28 ∨ p6 / 210 = 29 ∨ p6 / 210 = 30 ∨ p6 / 210 = 31 ∨ p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 ∨ p6 / 210 = 37 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 5880 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_5880 _ hr
        · have hp_eq : 6090 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_6090 _ hr
        · have hp_eq : 6300 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_6300 _ hr
        · have hp_eq : 6510 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_6510 _ hr
        · have hp_eq : 6720 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_6720 _ hr
        · have hp_eq : 6930 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_6930 _ hr
        · have hp_eq : 7140 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_7140 _ hr
        · have hp_eq : 7350 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_7350 _ hr
        · have hp_eq : 7560 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_7560 _ hr
        · have hp_eq : 7770 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_7770 _ hr
  · by_cases hlt1 : p6 / 210 < 57
    · by_cases hlt2 : p6 / 210 < 47
      · have hq : p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 ∨ p6 / 210 = 43 ∨ p6 / 210 = 44 ∨ p6 / 210 = 45 ∨ p6 / 210 = 46 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 7980 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_7980 _ hr
        · have hp_eq : 8190 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_8190 _ hr
        · have hp_eq : 8400 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_8400 _ hr
        · have hp_eq : 8610 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_8610 _ hr
        · have hp_eq : 8820 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_8820 _ hr
        · have hp_eq : 9030 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_9030 _ hr
        · have hp_eq : 9240 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_9240 _ hr
        · have hp_eq : 9450 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_9450 _ hr
        · have hp_eq : 9660 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_9660 _ hr
      · have hq : p6 / 210 = 47 ∨ p6 / 210 = 48 ∨ p6 / 210 = 49 ∨ p6 / 210 = 50 ∨ p6 / 210 = 51 ∨ p6 / 210 = 52 ∨ p6 / 210 = 53 ∨ p6 / 210 = 54 ∨ p6 / 210 = 55 ∨ p6 / 210 = 56 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 9870 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_9870 _ hr
        · have hp_eq : 10080 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_10080 _ hr
        · have hp_eq : 10290 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_10290 _ hr
        · have hp_eq : 10500 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_10500 _ hr
        · have hp_eq : 10710 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_10710 _ hr
        · have hp_eq : 10920 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_10920 _ hr
        · have hp_eq : 11130 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_11130 _ hr
        · have hp_eq : 11340 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_11340 _ hr
        · have hp_eq : 11550 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_11550 _ hr
        · have hp_eq : 11760 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_11760 _ hr
    · by_cases hlt2 : p6 / 210 < 66
      · have hq : p6 / 210 = 57 ∨ p6 / 210 = 58 ∨ p6 / 210 = 59 ∨ p6 / 210 = 60 ∨ p6 / 210 = 61 ∨ p6 / 210 = 62 ∨ p6 / 210 = 63 ∨ p6 / 210 = 64 ∨ p6 / 210 = 65 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h
        · have hp_eq : 11970 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_11970 _ hr
        · have hp_eq : 12180 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_12180 _ hr
        · have hp_eq : 12390 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_12390 _ hr
        · have hp_eq : 12600 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_12600 _ hr
        · have hp_eq : 12810 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_12810 _ hr
        · have hp_eq : 13020 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_13020 _ hr
        · have hp_eq : 13230 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_13230 _ hr
        · have hp_eq : 13440 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_13440 _ hr
        · have hp_eq : 13650 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_13650 _ hr
      · have hq : p6 / 210 = 66 ∨ p6 / 210 = 67 ∨ p6 / 210 = 68 ∨ p6 / 210 = 69 ∨ p6 / 210 = 70 ∨ p6 / 210 = 71 ∨ p6 / 210 = 72 ∨ p6 / 210 = 73 ∨ p6 / 210 = 74 ∨ p6 / 210 = 75 := by omega
        rcases hq with h|h|h|h|h|h|h|h|h|h
        · have hp_eq : 13860 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_13860 _ hr
        · have hp_eq : 14070 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_14070 _ hr
        · have hp_eq : 14280 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_14280 _ hr
        · have hp_eq : 14490 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_14490 _ hr
        · have hp_eq : 14700 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_14700 _ hr
        · have hp_eq : 14910 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_14910 _ hr
        · have hp_eq : 15120 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_15120 _ hr
        · have hp_eq : 15330 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_15330 _ hr
        · have hp_eq : 15540 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_15540 _ hr
        · have hp_eq : 15750 + p6 % 210 = p6 := by omega
          rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_15750 _ hr

theorem ok_t8_1_1_0 : checkBoxB6 14002993901325 27835100890912 153 489 0 MOD210_COP = true := by decide +kernel
theorem ok_t8_1_1_210 : checkBoxB6 14002993901325 27835100890912 153 489 210 MOD210_COP = true := by decide +kernel
theorem ok_t8_1_1_420 : checkBoxB6 14002993901325 27835100890912 153 489 420 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 153 ≤ p6) (hub : p6 ≤ 489) :
    checkP6 14002993901325 27835100890912 153 489 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 := by omega
  rcases hq with h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_420 _ hr


lemma split_e11 {e11 : ℕ} (hlo : 2 ≤ e11) (hhi : ¬ 10 ≤ e11) (h3 : e11 ≠ 3) (h5 : e11 ≠ 5) (h7 : e11 ≠ 7) (h9 : e11 ≠ 9) :
    e11 = 2 ∨ e11 = 4 ∨ e11 = 6 ∨ e11 = 8 := by
  have hlt : e11 < 10 := Nat.lt_of_not_le hhi
  interval_cases e11 <;> first | exact absurd rfl h3 | exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h9 | decide

lemma split_e13 {e13 : ℕ} (hlo : 1 ≤ e13) (hhi : ¬ 8 ≤ e13) (h2 : e13 ≠ 2) (h5 : e13 ≠ 5) :
    e13 = 1 ∨ e13 = 3 ∨ e13 = 4 ∨ e13 = 6 ∨ e13 = 7 := by
  have hlt : e13 < 8 := Nat.lt_of_not_le hhi
  interval_cases e13 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | decide

lemma split_e5 {e5 : ℕ} (hlo : 1 ≤ e5) (hhi : ¬ 6 ≤ e5) (h2 : e5 ≠ 2) (h5 : e5 ≠ 5) :
    e5 = 1 ∨ e5 = 3 ∨ e5 = 4 := by
  have hlt : e5 < 6 := Nat.lt_of_not_le hhi
  interval_cases e5 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | decide


lemma check_all_triples {n w7 s7 e11 e13 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he11 : 2 ≤ e11) (he13 : 1 ≤ e13) (he5 : 1 ≤ e5)
    (he11_big : ¬ 10 ≤ e11) (he13_big : ¬ 8 ≤ e13) (he5_big : ¬ 6 ≤ e5)
    (hp6_lo : 153 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 124 * powSum 11 e11 * powSum 13 e13 * powSum 67 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 124 * powSum 11 e11 * powSum 13 e13 * powSum 67 e5 * powSum p6 e6 < 2 * (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot3_s7 : ¬ 3 ∣ s7)
    (hnot11_s7 : ¬ 11 ∣ s7)
    (hnot13_s7 : ¬ 13 ∣ s7)
    (hnot67_s7 : ¬ 67 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he11_ne3 : e11 ≠ 3 := by
    rintro rfl; have hq : 3 ∣ powSum 11 3 := ⟨488, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne5 : e11 ≠ 5 := by
    rintro rfl; have hq : 3 ∣ powSum 11 5 := ⟨59052, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne7 : e11 ≠ 7 := by
    rintro rfl; have hq : 3 ∣ powSum 11 7 := ⟨7145296, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne9 : e11 ≠ 9 := by
    rintro rfl; have hq : 3 ∣ powSum 11 9 := ⟨864580820, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he13_ne2 : e13 ≠ 2 := by
    rintro rfl; have hq : 3 ∣ powSum 13 2 := ⟨61, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he13_ne5 : e13 ≠ 5 := by
    rintro rfl; have hq : 3 ∣ powSum 13 5 := ⟨134078, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he5_ne2 : e5 ≠ 2 := by
    rintro rfl; have hq : 3 ∣ powSum 67 2 := ⟨1519, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he5_ne5 : e5 ≠ 5 := by
    rintro rfl; have hq : 3 ∣ powSum 67 5 := ⟨456860516, by simp only [powSum]⟩
    exact hnot3_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he11_or : e11 = 2 ∨ e11 = 4 ∨ e11 = 6 ∨ e11 = 8 := split_e11 he11 he11_big he11_ne3 he11_ne5 he11_ne7 he11_ne9
  have he13_or : e13 = 1 ∨ e13 = 3 ∨ e13 = 4 ∨ e13 = 6 ∨ e13 = 7 := split_e13 he13 he13_big he13_ne2 he13_ne5
  have he5_or : e5 = 1 ∨ e5 = 3 ∨ e5 = 4 := split_e5 he5 he5_big he5_ne2 he5_ne5
  rcases he11_or with rfl | rfl | rfl | rfl
  · rcases he13_or with rfl | rfl | rfl | rfl | rfl
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 1 * 67 ^ 1 = 7904325 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 1 * powSum 67 1 = 15700384 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 7904325) (s5 := 15700384) (lo6 := 153) (ub6 := 436)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_1_1_p6 hp6 hlo hub)
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 1 * 67 ^ 3 = 35482514925 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 1 * powSum 67 3 = 70494724160 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 35482514925) (s5 := 70494724160) (lo6 := 153) (ub6 := 450)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_1_3_p6 hp6 hlo hub)
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 1 * 67 ^ 4 = 2377328499975 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 1 * powSum 67 4 = 4723146749608 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 2377328499975) (s5 := 4723146749608) (lo6 := 153) (ub6 := 450)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_1_4_p6 hp6 hlo hub)
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 3 * 67 ^ 1 = 1335830925 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 3 * powSum 67 1 = 2669065280 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 1335830925) (s5 := 2669065280) (lo6 := 153) (ub6 := 3084)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_3_1_p6 hp6 hlo hub)
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 3 * 67 ^ 3 = 5996545022325 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 3 * powSum 67 3 = 11984103107200 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 5996545022325) (s5 := 11984103107200) (lo6 := 153) (ub6 := 4001)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_3_3_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 4 * 67 ^ 1 = 17365802025 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 4 * powSum 67 1 = 34698970096 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 17365802025) (s5 := 34698970096) (lo6 := 153) (ub6 := 3190)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_4_1_p6 hp6 hlo hub)
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 4 * 67 ^ 3 = 77955085290225 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 4 * powSum 67 3 = 155798375731040 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 77955085290225) (s5 := 155798375731040) (lo6 := 153) (ub6 := 4181)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_4_3_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 6 * 67 ^ 1 = 2934820542225 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 6 * powSum 67 1 = 5864141646608 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 2934820542225) (s5 := 5864141646608) (lo6 := 153) (ub6 := 3199)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_6_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 7 * 67 ^ 1 = 38152667048925 := by norm_num
        have hs : 124 * powSum 11 2 * powSum 13 7 * powSum 67 1 = 76233842527360 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 38152667048925) (s5 := 76233842527360) (lo6 := 153) (ub6 := 3199)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t2_7_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
  · rcases he13_or with rfl | rfl | rfl | rfl | rfl
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 4 * 13 ^ 1 * 67 ^ 1 = 956423325 := by norm_num
        have hs : 124 * powSum 11 4 * powSum 13 1 * powSum 67 1 = 1901163040 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 956423325) (s5 := 1901163040) (lo6 := 153) (ub6 := 489)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t4_1_1_p6 hp6 hlo hub)
      · have hw : 3 * 5 ^ 2 * 11 ^ 4 * 13 ^ 1 * 67 ^ 3 = 4293384305925 := by norm_num
        have hs : 124 * powSum 11 4 * powSum 13 1 * powSum 67 3 = 8536222049600 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 4293384305925) (s5 := 8536222049600) (lo6 := 153) (ub6 := 507)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t4_1_3_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 4 * 13 ^ 3 * 67 ^ 1 = 161635541925 := by norm_num
        have hs : 124 * powSum 11 4 * powSum 13 3 * powSum 67 1 = 323197716800 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 161635541925) (s5 := 323197716800) (lo6 := 153) (ub6 := 13216)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t4_3_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 4 * 13 ^ 4 * 67 ^ 1 = 2101262045025 := by norm_num
        have hs : 124 * powSum 11 4 * powSum 13 4 * powSum 67 1 = 4201706115760 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 2101262045025) (s5 := 4201706115760) (lo6 := 153) (ub6 := 15411)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t4_4_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
  · rcases he13_or with rfl | rfl | rfl | rfl | rfl
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 6 * 13 ^ 1 * 67 ^ 1 = 115727222325 := by norm_num
        have hs : 124 * powSum 11 6 * powSum 13 1 * powSum 67 1 = 230042144416 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 115727222325) (s5 := 230042144416) (lo6 := 153) (ub6 := 489)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t6_1_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 6 * 13 ^ 3 * 67 ^ 1 = 19557900572925 := by norm_num
        have hs : 124 * powSum 11 6 * powSum 13 3 * powSum 67 1 = 39107164550720 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 19557900572925) (s5 := 39107164550720) (lo6 := 153) (ub6 := 13585)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t6_3_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 6 * 13 ^ 4 * 67 ^ 1 = 254252707448025 := by norm_num
        have hs : 124 * powSum 11 6 * powSum 13 4 * powSum 67 1 = 508409570741104 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 254252707448025) (s5 := 508409570741104) (lo6 := 153) (ub6 := 15914)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t6_4_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
  · rcases he13_or with rfl | rfl | rfl | rfl | rfl
    · rcases he5_or with rfl | rfl | rfl
      · have hw : 3 * 5 ^ 2 * 11 ^ 8 * 13 ^ 1 * 67 ^ 1 = 14002993901325 := by norm_num
        have hs : 124 * powSum 11 8 * powSum 13 1 * powSum 67 1 = 27835100890912 := by simp only [powSum]
        rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
        rw [hs] at hnot3_s7; rw [hw] at hn_eq
        exact get_checkW7_case (w5 := 14002993901325) (s5 := 27835100890912) (lo6 := 153) (ub6 := 489)
          hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
          (by norm_num) (by norm_num) (by norm_num)
          hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot3_s7 (fun hlo hub => ok_t8_1_1_p6 hp6 hlo hub)
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
      · exact (size_kill_p678 hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (by norm_num [LIMIT])).elim
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])
    · exfalso
      have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl <;> omega
      exact size_kill_bound hsize hp6_lo hp67 hp78 he6 he7 he8 hn_eq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he5_ge)) (by norm_num [LIMIT])

/- ## Section 5: `CovBad BAD10725` lifting up to `w7` and `n` -/

lemma coprime_10725_gt13 {q : ℕ} (e11 e13 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w5_gt_p5 {q : ℕ} (e11 e13 e5 : ℕ) (hq : q.Prime) (hqp : 67 < q) :
    Nat.Coprime (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5) q :=
  Nat.Coprime.mul_left
    (coprime_10725_gt13 e11 e13 hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq hqp)

lemma covBad_of_w7 {n e11 e13 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT)
    (he11 : 2 ≤ e11) (he13 : 1 ≤ e13) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 153 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD10725 (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      94 * (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  have he11_1 : 1 ≤ e11 := le_trans (by decide : 1 ≤ 2) he11
  set w4 := 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13
  set U4 := 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 10096
  have hcov4 : CovBad BAD10725 w4 U4 := covBad_lift_10725_e11_e13 e11 e13 he11_1 he13
  have hw4_pos : 0 < w4 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e11)) (pow_pos (by decide) e13)
  have hU4_ge : 111056 ≤ U4 := by
    have h11 : 11 ≤ 11 ^ (e11 - 1) := by
      have : 1 ≤ e11 - 1 := by omega
      exact Nat.le_self_pow (Nat.ne_of_gt this) 11
    have h13 : 1 ≤ 13 ^ (e13 - 1) := Nat.one_le_pow _ 13 (by decide)
    have h1 : 11 * 1 * 10096 ≤ U4 := Nat.mul_le_mul_right 10096 (Nat.mul_le_mul h11 h13)
    have h2 : 111056 = 11 * 1 * 10096 := by norm_num
    rw [h2]; exact h1
  have hrat4 : 94 * w4 ≤ 100 * U4 := by
    have hbase : 94 * 10725 ≤ 100 * 10096 := by norm_num
    have h1 := Nat.mul_le_mul_left (11 ^ (e11 - 1) * 13 ^ (e13 - 1)) hbase
    have hm : 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 10725 = w4 := by
      have hp11 : 11 ^ (e11 - 1) * 11 ^ 1 = 11 ^ e11 := by rw [← pow_add, Nat.sub_add_cancel he11_1]
      have hp13 : 13 ^ (e13 - 1) * 13 ^ 1 = 13 ^ e13 := by rw [← pow_add, Nat.sub_add_cancel he13]
      calc 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 10725
          = 3 * 5 ^ 2 * (11 ^ (e11 - 1) * 11 ^ 1) * (13 ^ (e13 - 1) * 13 ^ 1) := by ring
        _ = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 := by rw [hp11, hp13]
    have hl : 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * (94 * 10725) = 94 * w4 := by rw [← hm]; ring
    have hr : 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * (100 * 10096) = 100 * U4 := by dsimp only [U4]; ring
    linarith only [h1, hl, hr]
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 67) hw4_pos
    (coprime_10725_gt13 e11 e13 (by decide) (by decide)) hcov4 bad_le_10725 bad_run_10725
    (by linarith only [hU4_ge] : (1 + 1) * 67 + 10 ≤ U4) e5
  set w5 := w4 * 67 ^ e5
  set U5 := 67 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hrat5 : 94 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (67 ^ e5) hrat4
    linarith only [h1, show 67 ^ e5 * (94 * w4) = 94 * w5 by dsimp [w5]; ring,
      show 67 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have h5p : 67 ≤ 67 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 67
  have hw5_ge : 7904325 ≤ w5 := by
    have h11p : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
    have h13p : 13 ≤ 13 ^ e13 := Nat.le_self_pow (Nat.ne_of_gt he13) 13
    have h1 : 3 * 5 ^ 2 * 11 ^ 2 * 13 * 67 ≤ w5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 5 ^ 2) h11p) h13p) h5p
    have h2 : 7904325 = 3 * 5 ^ 2 * 11 ^ 2 * 13 * 67 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 7440752 ≤ U5 := by
    have h1 : 67 * 111056 ≤ U5 := Nat.mul_le_mul h5p hU4_ge
    have h2 : 7440752 = 67 * 111056 := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e11 e13 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e11 e13 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 51000 := by
    by_contra hge
    have hge' : 51000 ≤ p6 := not_lt.mp hge
    have h1 : 51000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 51000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 51000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 7904325 * 51000 * 51000 * 51000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (1 + 1) * p6 + 10 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_10725 bad_run_10725 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 94 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (94 * w5) = 94 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 1209361725 ≤ w6 := by
    have h1 : 7904325 * 153 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 1209361725 = 7904325 * 153 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 910000 := by
    by_contra hge
    have hge' : 910000 ≤ p7 := not_lt.mp hge
    have h1 : 910000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 910000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 1209361725 * 910000 * 910000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (1 + 1) * p7 + 10 ≤ U6 := by linarith only [hw6_ge, hrat6, hp7_lt]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_10725 bad_run_10725 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 94 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (94 * w6) = 94 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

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

lemma d7_eq2_of_le5 {w s : ℕ} (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w) (hle : ¬ 6 ≤ 2 * w - s) :
    2 * w - s = 2 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma excess_mod4_of_odd {n sn : ℕ} (hodd : Odd n) (h4 : 4 ∣ sn) (hlt : 2 * n < sn) :
    (sn - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma lt_div3_of_mul6 {w d p : ℕ} (hd : 6 ≤ d) (hlt : d * p < 2 * w) : 3 * p < w := by
  have h1 : 6 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

/- ## Section 6: Main assembly for `10725_67` -/

lemma main_factored {n e11 e13 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he11 : 2 ≤ e11) (he13 : 1 ≤ e13) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 153 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he11_big : 10 ≤ e11
  · exfalso
    have h11 : 11 ^ 10 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11_big
    have h13 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (Nat.ne_of_gt he13) 13
    have h5 : 67 ≤ 67 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 67
    have h6 : 153 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 155 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 157 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 5 ^ 2 * 11 ^ 10 * 13 * 67 * 153 * 155 * 157 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 5 ^ 2) h11) h13) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he13_big : 8 ≤ e13
  · exfalso
    have h11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
    have h13 : 13 ^ 8 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide : 0 < 13) he13_big
    have h5 : 67 ≤ 67 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 67
    have h6 : 153 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 155 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 157 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 5 ^ 2 * 11 ^ 2 * 13 ^ 8 * 67 * 153 * 155 * 157 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 5 ^ 2) h11) h13) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he5_big : 6 ≤ e5
  · exfalso
    have h11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
    have h13 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (Nat.ne_of_gt he13) 13
    have h5 : 67 ^ 6 ≤ 67 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 67) he5_big
    have h6 : 153 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 155 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 157 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 5 ^ 2 * 11 ^ 2 * 13 * 67 ^ 6 * 153 * 155 * 157 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 5 ^ 2) h11) h13) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13 * 67 ^ e5
  set s5 := 124 * powSum 11 e11 * powSum 13 e13 * powSum 67 e5
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e11))
      (pow_pos (by decide) e13)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e11 e13 e5 hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e11 e13 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_p5 e11 e13 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime 3 (5 ^ 2) := (Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide) |>.pow_right 2
    have hc2 : Nat.Coprime (3 * 5 ^ 2) (11 ^ e11) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e11
    have hc3 : Nat.Coprime (3 * 5 ^ 2 * 11 ^ e11) (13 ^ e13) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e13
    have hc4 : Nat.Coprime (3 * 5 ^ 2 * 11 ^ e11 * 13 ^ e13) (67 ^ e5) :=
      (coprime_10725_gt13 e11 e13 (by decide) (by decide)).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    have h5 : sigma 1 (5 ^ 2) = 31 := by have := (powSum_eq_sigma (by decide : Nat.Prime 5) 2).symm; simpa [powSum] using this
    rw [h3, h5, ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma (by decide : Nat.Prime 13), ← powSum_eq_sigma (by decide : Nat.Prime 67)]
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
  have h3_w7 : 3 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (⟨25, by norm_num⟩ : 3 ∣ 3 * 5 ^ 2) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e11 := dvd_pow_self 11 (by omega)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h13_w7 : 13 ∣ w7 := by
    have hd : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (Nat.ne_of_gt he13)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h67_w7 : 67 ∣ w7 := by
    have hd : 67 ∣ 67 ^ e5 := dvd_pow_self 67 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have h75_odd : Odd (3 * 5 ^ 2) := ⟨37, by norm_num⟩
    have h11_odd : Odd 11 := ⟨5, by norm_num⟩
    have h13_odd : Odd 13 := ⟨6, by norm_num⟩
    have hp5_odd : Odd 67 := ⟨33, by norm_num⟩
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((h75_odd.mul h11_odd.pow).mul h13_odd.pow).mul hp5_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow)
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have h4_s7 : 4 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (⟨31, by norm_num⟩ : 4 ∣ 124) _) _) _) _) _
  -- Step 1: Prove `6 ≤ 2 * w7 - s7` via `check_all_triples`
  have hd7_ge6 : 6 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_2 : 2 * w7 - s7 = 2 := d7_eq2_of_le5 hodd_w7 h4_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ s7 := by
      intro q hqw hq2 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rw [hd7_2] at hqd; exact hq2 hqd
    have hchk := check_all_triples hsize hp6 hp7 hp8 he11 he13 he5 he11_big he13_big he5_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef6 hdef7 hab_raw
      (hnot_dvd h3_w7 (by decide))
      (hnot_dvd h11_w7 (by decide))
      (hnot_dvd h13_w7 (by decide))
      (hnot_dvd h67_w7 (by decide))
    exact hlt (checkW7_d7_ge6 hdef7 hchk)
  -- Step 2: Lift `CovBad BAD10725` from `w7` to `n` using `6 ≤ d7` (`3 * p8 < w7`)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he11 he13 he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 3 * p8 < w7 := lt_div3_of_mul6 hd7_ge6 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 187451067375 ≤ w7 := by
    have h11p : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11
    have h13p : 13 ≤ 13 ^ e13 := Nat.le_self_pow (Nat.ne_of_gt he13) 13
    have h5p : 67 ≤ 67 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 67
    have h6p : 153 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 155 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 5 ^ 2 * 11 ^ 2 * 13 * 67 * 153 * 155 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 5 ^ 2) h11p) h13p) h5p) h6p) h7p
    have h2 : 187451067375 = 3 * 5 ^ 2 * 11 ^ 2 * 13 * 67 * 153 * 155 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 94 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (1 + 1) * p8 + 10 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_10725 bad_run_10725 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 94 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (94 * w7) = 94 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  -- Step 3: Eliminate `E ∈ BAD10725` (`E ∈ {2, 10}`)
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD10725 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s7 _
    have hE_mod4 : E % 4 = 2 :=
      excess_mod4_of_odd hodd_n h4_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    have hE_cases : E = 2 ∨ E = 10 := by
      simp only [BAD10725, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h
      · exact Or.inl h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · exact Or.inr h
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 10 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq2 hq10 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h2 | h10
      · rw [h2] at hqE; exact hq2 hqE
      · rw [h10] at hqE; exact hq10 hqE
    have hnot3_sn := hnot_sn h3_w7 (by decide) (by decide)
    have hnot11_sn := hnot_sn h11_w7 (by decide) (by decide)
    have hnot13_sn := hnot_sn h13_w7 (by decide) (by decide)
    have hnot67_sn := hnot_sn h67_w7 (by decide) (by decide)
    have hchk := check_all_triples hsize hp6 hp7 hp8 he11 he13 he5 he11_big he13_big he5_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef6 hdef7 hab_raw
      (fun h => hnot3_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot67_sn (dvd_mul_of_dvd_left h _))
    have hs7_10 : 10 < s7 := by
      have hpos : 1 ≤ powSum 11 e11 * powSum 13 e13 * powSum 67 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e11) (powSum_pos 13 e13))
          (powSum_pos 67 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 124 * (powSum 11 e11 * powSum 13 e13 * powSum 67 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    have h3_p8 : powSum p8 e8 % 3 ≠ 0 := fun h0 => hnot3_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_10 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      h3_p8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, _, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  have he2 : x2.2 = 2 := (hx2e rfl).symm
  have hx4_le' : 1 ≤ x4.2 := hx4_le
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 * 5 ^ 2 * 11 ^ x3.2 * 13 ^ x4.2 * 67 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
        he1, he2]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx3_le hx4_le' hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox10725_67

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.OddWeirdBox10725_67.main
