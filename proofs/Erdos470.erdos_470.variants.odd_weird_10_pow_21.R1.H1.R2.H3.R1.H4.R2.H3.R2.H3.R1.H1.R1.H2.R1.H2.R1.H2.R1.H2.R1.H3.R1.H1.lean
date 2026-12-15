import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1`

Proves `closes [(3, 1, true), (7, 1, false), (11, 1, false), (13, 2, true), (31, 1, false), (37, 1, false)] 49 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `39039 = 3 * 7 * 11 * 13^2`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`,
   `step = 2`, `U = 31202`, `79 * 39039 ≤ 100 * 31202`), lifted across `7^(e2-1)` via
   `ModCover(39039, 7) = [1, 3, 11, 13]` (sum 28), across `11^(e3-1)` via
   `ModCover(39039, 11) = [1, 3, 7, 13]` (sum 24), and unconditionally across `31^ea`, `37^eb`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {6, 30}` checker:** Across the 72 surviving exponent tuples
   (with `7, 11, 13, 31, 37 ∤ s`), proving `4 * p8 < w7` (`3 * p8 + 30 ≤ U7`) and eliminating `E ∈ {6, 30}`.
-/

namespace OMA.OddWeirdBox39039_31_37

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

lemma ok_cov_39039 :
    checkCovBad BAD39039 30 39039 174 [1, 3, 7, 11, 13, 21, 33, 39, 77] [91, 143, 169, 231, 273, 429, 507, 1001, 1183, 1859, 3003, 3549, 5577, 13013] = true := by
  decide +kernel

lemma covBad_base_39039 : CovBad BAD39039 39039 31202 := by
  have h := covBad_of_check ok_cov_39039
  have hu : 174 + ([91, 143, 169, 231, 273, 429, 507, 1001, 1183, 1859, 3003, 3549, 5577, 13013] : List ℕ).sum = 31202 := by decide
  rwa [hu] at h

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 8` and `E ∉ {6, 30}` (`7, 11, 13, 19, 23 ∤ s`) -/

lemma ok_mod_39039_7 : checkModCover 39039 7 28 [1, 3, 11, 13] = true := by decide +kernel
lemma ok_mod_39039_11 : checkModCover 39039 11 24 [1, 3, 7, 13] = true := by decide +kernel

lemma covBad_lift_39039_e7_e11 (e2 e3 : ℕ) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) :
    CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2) (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 31202) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 39039)
    covBad_base_39039 bad_le_39039 ok_mod_39039_7 (by decide : 7 * (30 + 1) + 28 ≤ 31202 + 1) (e2 - 1)
  have hm1_pos : 0 < 39039 * 7 ^ (e2 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 31202 ≤ 7 ^ (e2 - 1) * 31202 := Nat.le_mul_of_pos_left 31202 (pow_pos (by decide) _)
  have hp11 := checkModCover_sound ok_mod_39039_11
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 11) hm1_pos h1 bad_le_39039
    (fun b hb => ⟨dvd_mul_of_dvd_left (hp11.1 b hb).1 _, (hp11.1 b hb).2⟩) hp11.2 (by omega) (e3 - 1)
  have hm : 39039 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 := by
    have h7 : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    have h11 : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    calc 39039 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1)
        = 3 * (7 ^ 1 * 7 ^ (e2 - 1)) * (11 ^ 1 * 11 ^ (e3 - 1)) * 13 ^ 2 := by ring
      _ = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 := by rw [h7, h11]
  have hU : 11 ^ (e3 - 1) * (7 ^ (e2 - 1) * 31202) = 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 31202 := by ring
  rwa [hm, hU] at h2

def hasSmallFactor43 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0

def hasKill39039 (s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 13) 0 ||
  Nat.beq (s % 31) 0 || Nat.beq (s % 37) 0

def checkE8Pow (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      hasKill39039 s8p ||
        (!Nat.beq (s7 * s8p - 2 * w7 * pe8) 6 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 30)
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
      let ok1 := checkE8One w7 s7 p7 d7 6 && checkE8One w7 s7 p7 d7 30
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
     hasSmallFactor43 p7 then true
  else checkP7Pow w6 s6 p7 6 p7 (p7 + 1)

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
     hasSmallFactor43 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow w5 s5 p6 6 p6 (p6 + 1)

def checkBoxB6 (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness of the checker -/

lemma hasSmallFactor43_false_of_prime {p : ℕ} (hp : p.Prime) (hp43 : 43 < p) :
    hasSmallFactor43 p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [hasSmallFactor43,
    beq_false (nd 11 (by decide) (by omega)), beq_false (nd 13 (by decide) (by omega)),
    beq_false (nd 17 (by decide) (by omega)), beq_false (nd 19 (by decide) (by omega)),
    beq_false (nd 23 (by decide) (by omega)), beq_false (nd 29 (by decide) (by omega)),
    beq_false (nd 31 (by decide) (by omega)), beq_false (nd 37 (by decide) (by omega)),
    beq_false (nd 41 (by decide) (by omega)), beq_false (nd 43 (by decide) (by omega)), Bool.false_or]

lemma hasKill39039_false {s : ℕ}
    (h7 : s % 7 ≠ 0) (h11 : s % 11 ≠ 0) (h13 : s % 13 ≠ 0)
    (h31 : s % 31 ≠ 0) (h37 : s % 37 ≠ 0) :
    hasKill39039 s = false := by
  simp only [hasKill39039, beq_false h7, beq_false h11, beq_false h13,
    beq_false h31, beq_false h37, Bool.false_or]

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
    (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 30) → False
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
      rcases hE with h6 | h30
      · rw [h6] at h; exact Bool.false_ne_true h.1.symm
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
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 30) : False := by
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
    rcases hE with h6 | h30
    · exact checkE8One_sound hp8 hp78 hp8_gt7 (by omega) (by omega) hdef7 hlim hkill hchk.1.1 h6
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
    (hp7_43 : 43 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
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
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor43 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor43_false_of_prime hp7 hp7_43]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 6 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 6 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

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
    (hp6_43 : 43 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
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
      hasSmallFactor43 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor43_false_of_prime hp6 hp6_43]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow w5 s5 p6 6 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 6 hp6.pos hstart e6 he6 hlim6e hdef6 hkill6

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
    (hlo6_ge : 43 < lo6)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7 : ¬ 7 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot11 : ¬ 11 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot13 : ¬ 13 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot31 : ¬ 31 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot37 : ¬ 37 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot31 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot37 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot31 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot37 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `39039_31_37` -/

theorem ok_t1_1_1_1_0 : checkBoxB6 44777733 85450752 49 63 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 63) :
    checkP6 44777733 85450752 49 63 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_1_0 _ hr

theorem ok_t1_1_1_3_0 : checkBoxB6 61300716477 117067530240 49 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 61300716477 117067530240 49 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_3_0 _ hr

theorem ok_t1_1_1_6_0 : checkBoxB6 3105065191709481 5929824773173248 49 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 3105065191709481 5929824773173248 49 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_6_0 _ hr

theorem ok_t1_1_2_1_0 : checkBoxB6 1388109723 2651643648 49 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 1388109723 2651643648 49 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_2_1_0 _ hr

theorem ok_t1_1_2_3_0 : checkBoxB6 1900322210787 3632751797760 49 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 1900322210787 3632751797760 49 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_2_3_0 _ hr

theorem ok_t1_1_6_1_0 : checkBoxB6 1281948479494683 2448930797068032 49 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 1281948479494683 2448930797068032 49 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_1_0 _ hr

theorem ok_t1_3_1_1_0 : checkBoxB6 5418105693 10424991744 49 77 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 77) :
    checkP6 5418105693 10424991744 49 77 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_1_1_0 _ hr

theorem ok_t1_3_1_3_0 : checkBoxB6 7417386693717 14282238689280 49 78 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 78) :
    checkP6 7417386693717 14282238689280 49 78 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_1_3_0 _ hr

theorem ok_t1_3_2_1_0 : checkBoxB6 167961276483 323500525056 49 79 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 79) :
    checkP6 167961276483 323500525056 49 79 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_2_1_0 _ hr

theorem ok_t1_3_2_3_0 : checkBoxB6 229938987505227 443195719326720 49 80 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 80) :
    checkP6 229938987505227 443195719326720 49 80 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_2_3_0 _ hr

theorem ok_t1_4_1_1_0 : checkBoxB6 59599162623 114682030080 49 77 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 77) :
    checkP6 59599162623 114682030080 49 77 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_1_0 _ hr

theorem ok_t1_4_1_3_0 : checkBoxB6 81591253630887 157114381209600 49 78 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 78) :
    checkP6 81591253630887 157114381209600 49 78 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_3_0 _ hr

theorem ok_t1_4_2_1_0 : checkBoxB6 1847574041313 3558726745920 49 79 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 79) :
    checkP6 1847574041313 3558726745920 49 79 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_1_0 _ hr

theorem ok_t1_4_2_3_0 : checkBoxB6 2529328862557497 4875455641910400 49 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2529328862557497 4875455641910400 49 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_3_0 _ hr

theorem ok_t1_6_1_1_0 : checkBoxB6 7211498677383 13876611090432 49 77 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 77) :
    checkP6 7211498677383 13876611090432 49 77 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_1_0 _ hr

theorem ok_t1_6_2_1_0 : checkBoxB6 223556458998873 430608587899968 49 79 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 79) :
    checkP6 223556458998873 430608587899968 49 79 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_2_1_0 _ hr

theorem ok_t1_7_1_1_0 : checkBoxB6 79326485451213 152642729115648 49 77 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 77) :
    checkP6 79326485451213 152642729115648 49 77 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_1_1_0 _ hr

theorem ok_t1_7_2_1_0 : checkBoxB6 2459121048987603 4736694687869952 49 72 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 72) :
    checkP6 2459121048987603 4736694687869952 49 72 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_2_1_0 _ hr

theorem ok_t2_1_1_1_0 : checkBoxB6 313444131 608836608 49 102 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 102) :
    checkP6 313444131 608836608 49 102 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_1_0 _ hr

theorem ok_t2_1_1_3_0 : checkBoxB6 429105015339 834106152960 49 104 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 104) :
    checkP6 429105015339 834106152960 49 104 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_3_0 _ hr

theorem ok_t2_1_2_1_0 : checkBoxB6 9716768061 18892960992 49 105 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 105) :
    checkP6 9716768061 18892960992 49 105 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_2_1_0 _ hr

theorem ok_t2_1_2_3_0 : checkBoxB6 13302255475509 25883356559040 49 108 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 108) :
    checkP6 13302255475509 25883356559040 49 108 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_2_3_0 _ hr

theorem ok_t2_3_1_1_0 : checkBoxB6 37926739851 74278066176 49 142 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 142) :
    checkP6 37926739851 74278066176 49 142 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_1_0 _ hr

theorem ok_t2_3_1_3_0 : checkBoxB6 51921706856019 101760950661120 49 147 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 147) :
    checkP6 51921706856019 101760950661120 49 147 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_3_0 _ hr

theorem ok_t2_3_2_1_0 : checkBoxB6 1175728935381 2304941241024 50 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 50 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 1175728935381 2304941241024 50 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_2_1_0 _ hr

theorem ok_t2_3_2_3_0 : checkBoxB6 1609572912536589 3157769500202880 52 83 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 52 ≤ p6) (hub : p6 ≤ 83) :
    checkP6 1609572912536589 3157769500202880 52 83 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_2_3_0 _ hr

theorem ok_t2_4_1_1_0 : checkBoxB6 417194138361 817109464320 49 142 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 142) :
    checkP6 417194138361 817109464320 49 142 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_1_0 _ hr

theorem ok_t2_4_1_3_0 : checkBoxB6 571138775416209 1119439966118400 50 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 50 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 571138775416209 1119439966118400 50 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_3_0 _ hr

theorem ok_t2_4_2_1_0 : checkBoxB6 12933018289191 25355928064680 50 150 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 50 ≤ p6) (hub : p6 ≤ 150) :
    checkP6 12933018289191 25355928064680 50 150 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_2_1_0 _ hr

theorem ok_t2_6_1_1_0 : checkBoxB6 50480490741681 98870854019328 49 142 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 142) :
    checkP6 50480490741681 98870854019328 49 142 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_1_0 _ hr

theorem ok_t2_6_2_1_0 : checkBoxB6 1564895212992111 3068086188787272 50 84 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 50 ≤ p6) (hub : p6 ≤ 84) :
    checkP6 1564895212992111 3068086188787272 50 84 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_2_1_0 _ hr

theorem ok_t2_7_1_1_0 : checkBoxB6 555285398158491 1087579444948992 49 119 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 119) :
    checkP6 555285398158491 1087579444948992 49 119 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_1_0 _ hr

theorem ok_t3_1_1_1_0 : checkBoxB6 2194108917 4272537600 49 111 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 111) :
    checkP6 2194108917 4272537600 49 111 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_1_0 _ hr

theorem ok_t3_1_1_3_0 : checkBoxB6 3003735107373 5853376512000 49 114 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 114) :
    checkP6 3003735107373 5853376512000 49 114 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_3_0 _ hr

theorem ok_t3_1_2_1_0 : checkBoxB6 68017376427 132582182400 49 116 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 116) :
    checkP6 68017376427 132582182400 49 116 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_1_0 _ hr

theorem ok_t3_1_2_3_0 : checkBoxB6 93115788328563 181637589888000 49 119 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 119) :
    checkP6 93115788328563 181637589888000 49 119 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_3_0 _ hr

theorem ok_t3_3_1_1_0 : checkBoxB6 265487178957 521249587200 54 161 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 54 ≤ p6) (hub : p6 ≤ 161) :
    checkP6 265487178957 521249587200 54 161 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_1_0 _ hr

theorem ok_t3_3_1_3_0 : checkBoxB6 363451947992133 714111934464000 56 138 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 56 ≤ p6) (hub : p6 ≤ 138) :
    checkP6 363451947992133 714111934464000 56 138 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_3_0 _ hr

theorem ok_t3_3_2_1_0 : checkBoxB6 8230102547667 16175026252800 57 171 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 57 ≤ p6) (hub : p6 ≤ 171) :
    checkP6 8230102547667 16175026252800 57 171 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_2_1_0 _ hr

theorem ok_t3_4_1_1_0 : checkBoxB6 2920358968527 5734101504000 54 162 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 54 ≤ p6) (hub : p6 ≤ 162) :
    checkP6 2920358968527 5734101504000 54 162 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_0 _ hr

theorem ok_t3_4_1_3_0 : checkBoxB6 3997971427913463 7855719060480000 57 61 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 57 ≤ p6) (hub : p6 ≤ 61) :
    checkP6 3997971427913463 7855719060480000 57 61 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_3_0 _ hr

theorem ok_t3_4_2_1_0 : checkBoxB6 90531128024337 177936337296000 57 171 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 57 ≤ p6) (hub : p6 ≤ 171) :
    checkP6 90531128024337 177936337296000 57 171 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_2_1_0 _ hr

theorem ok_t3_6_1_1_0 : checkBoxB6 353363435191767 693830554521600 54 139 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 54 ≤ p6) (hub : p6 ≤ 139) :
    checkP6 353363435191767 693830554521600 54 139 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_1_1_0 _ hr

theorem ok_t3_7_1_1_0 : checkBoxB6 3886997787109437 7632136455782400 54 61 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 54 ≤ p6) (hub : p6 ≤ 61) :
    checkP6 3886997787109437 7632136455782400 54 61 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_7_1_1_0 _ hr

theorem ok_t4_1_1_1_0 : checkBoxB6 15358762419 29918444544 49 113 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 113) :
    checkP6 15358762419 29918444544 49 113 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_1_0 _ hr

theorem ok_t4_1_1_3_0 : checkBoxB6 21026145751611 40988269025280 49 116 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 116) :
    checkP6 21026145751611 40988269025280 49 116 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_3_0 _ hr

theorem ok_t4_1_2_1_0 : checkBoxB6 476121634989 928406732256 49 117 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 117) :
    checkP6 476121634989 928406732256 49 117 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_1_0 _ hr

theorem ok_t4_1_2_3_0 : checkBoxB6 651810518299941 1271917223190720 49 113 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 113) :
    checkP6 651810518299941 1271917223190720 49 113 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_3_0 _ hr

theorem ok_t4_3_1_1_0 : checkBoxB6 1858410252699 3650050234368 55 164 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 164) :
    checkP6 1858410252699 3650050234368 55 164 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_1_0 _ hr

theorem ok_t4_3_1_3_0 : checkBoxB6 2544163635944931 5000568821084160 57 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 57 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2544163635944931 5000568821084160 57 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_3_0 _ hr

theorem ok_t4_3_2_1_0 : checkBoxB6 57610717833669 113265621335232 58 174 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 58 ≤ p6) (hub : p6 ≤ 174) :
    checkP6 57610717833669 113265621335232 58 174 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_2_1_0 _ hr

theorem ok_t4_4_1_1_0 : checkBoxB6 20442512779689 40153045781760 55 165 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 165) :
    checkP6 20442512779689 40153045781760 55 165 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1_0 _ hr

theorem ok_t4_4_2_1_0 : checkBoxB6 633717896170359 1245999201915240 59 114 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 59 ≤ p6) (hub : p6 ≤ 114) :
    checkP6 633717896170359 1245999201915240 59 114 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_2_1_0 _ hr

theorem ok_t4_6_1_1_0 : checkBoxB6 2473544046342369 4858548458037504 55 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2473544046342369 4858548458037504 55 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1_0 _ hr

theorem ok_t5_1_1_1_0 : checkBoxB6 107511336933 209439793152 49 113 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 113) :
    checkP6 107511336933 209439793152 49 113 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1_0 _ hr

theorem ok_t5_1_1_3_0 : checkBoxB6 147183020261277 286932516618240 49 116 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 116) :
    checkP6 147183020261277 286932516618240 49 116 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_3_0 _ hr

theorem ok_t5_1_2_1_0 : checkBoxB6 3332851444923 6499178581248 49 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 3332851444923 6499178581248 49 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_2_1_0 _ hr

theorem ok_t5_1_2_3_0 : checkBoxB6 4562673628099587 8903874656309760 49 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 4562673628099587 8903874656309760 49 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_2_3_0 _ hr

theorem ok_t5_3_1_1_0 : checkBoxB6 13008871768893 25551654764544 55 165 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 165) :
    checkP6 13008871768893 25551654764544 55 165 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_1_1_0 _ hr

theorem ok_t5_3_2_1_0 : checkBoxB6 403275024835683 792899786912256 59 133 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 59 ≤ p6) (hub : p6 ≤ 133) :
    checkP6 403275024835683 792899786912256 59 133 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_2_1_0 _ hr

theorem ok_t5_4_1_1_0 : checkBoxB6 143097589457823 281085655726080 56 166 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 56 ≤ p6) (hub : p6 ≤ 166) :
    checkP6 143097589457823 281085655726080 56 166 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_1_1_0 _ hr

theorem ok_t6_1_1_1_0 : checkBoxB6 752579358531 1466089233408 49 113 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 113) :
    checkP6 752579358531 1466089233408 49 113 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1_0 _ hr

theorem ok_t6_1_1_3_0 : checkBoxB6 1030281141828939 2008542249768960 49 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 1030281141828939 2008542249768960 49 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3_0 _ hr

theorem ok_t6_1_2_1_0 : checkBoxB6 23329960114461 45494581524192 49 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 23329960114461 45494581524192 49 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_2_1_0 _ hr

theorem ok_t6_3_1_1_0 : checkBoxB6 91062102382251 178862886475776 55 165 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 165) :
    checkP6 91062102382251 178862886475776 55 165 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_1_0 _ hr

theorem ok_t6_3_2_1_0 : checkBoxB6 2822925173849781 5550338945951424 59 68 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 59 ≤ p6) (hub : p6 ≤ 68) :
    checkP6 2822925173849781 5550338945951424 59 68 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_2_1_0 _ hr

theorem ok_t6_4_1_1_0 : checkBoxB6 1001683126204761 1967613925336320 56 97 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 56 ≤ p6) (hub : p6 ≤ 97) :
    checkP6 1001683126204761 1967613925336320 56 97 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_1_0 _ hr

theorem ok_t7_1_1_1_0 : checkBoxB6 5268055509717 10262635315200 49 113 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 113) :
    checkP6 5268055509717 10262635315200 49 113 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1_0 _ hr

theorem ok_t7_1_1_3_0 : checkBoxB6 7211967992802573 14059810381824000 49 49 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 49) :
    checkP6 7211967992802573 14059810381824000 49 49 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3_0 _ hr

theorem ok_t7_1_2_1_0 : checkBoxB6 163309720801227 318462402124800 49 118 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 118) :
    checkP6 163309720801227 318462402124800 49 118 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_2_1_0 _ hr

theorem ok_t7_3_1_1_0 : checkBoxB6 637434716675757 1252041508454400 55 114 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 55 ≤ p6) (hub : p6 ≤ 114) :
    checkP6 637434716675757 1252041508454400 55 114 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_1_1_0 _ hr

theorem ok_t10_1_1_1_0 : checkBoxB6 1806943039832931 3520084521950208 49 80 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 49 ≤ p6) (hub : p6 ≤ 80) :
    checkP6 1806943039832931 3520084521950208 49 80 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_1_1_0 _ hr


lemma split_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 11 ≤ e2) (h8 : e2 ≠ 8) (h9 : e2 ≠ 9) :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 := by
  have hlt : e2 < 11 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h8 | exact absurd rfl h9 | decide

lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_ea {ea : ℕ} (hlo : 1 ≤ ea) (hhi : ¬ 7 ≤ ea) (h3 : ea ≠ 3) (h4 : ea ≠ 4) (h5 : ea ≠ 5) :
    ea = 1 ∨ ea = 2 ∨ ea = 6 := by
  have hlt : ea < 7 := Nat.lt_of_not_le hhi
  interval_cases ea <;> first | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | decide

lemma split_eb {eb : ℕ} (hlo : 1 ≤ eb) (hhi : ¬ 7 ≤ eb) (h2 : eb ≠ 2) (h4 : eb ≠ 4) (h5 : eb ≠ 5) :
    eb = 1 ∨ eb = 3 ∨ eb = 6 := by
  have hlt : eb < 7 := Nat.lt_of_not_le hhi
  interval_cases eb <;> first | exact absurd rfl h2 | exact absurd rfl h4 | exact absurd rfl h5 | decide

lemma check_p_1_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 1 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 44777733 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 85450752 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 63 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 85450752 < 2 * 44777733) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 44777733) (s5 := 85450752) (lo6 := 49) (ub6 := 63)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 61300716477 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 117067530240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 64 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 117067530240 < 2 * 61300716477) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 61300716477) (s5 := 117067530240) (lo6 := 49) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 6 = 3105065191709481 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 1 * powSum 37 6 = 5929824773173248 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 64 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 5929824773173248 < 2 * 3105065191709481) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3105065191709481) (s5 := 5929824773173248) (lo6 := 49) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_1_6_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 96257020942993911 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 96257020942993911 ≤ 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 96257020942993911 = (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 1388109723 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 2651643648 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 64 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2651643648 < 2 * 1388109723) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1388109723) (s5 := 2651643648) (lo6 := 49) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 1900322210787 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 2 * powSum 37 3 = 3632751797760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 3632751797760 < 2 * 1900322210787) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1900322210787) (s5 := 3632751797760) (lo6 := 49) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_2_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1754987468428221027 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 1754987468428221027 ≤ 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 6 * 37 ^ eb := by
          rw [show 1754987468428221027 = (3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 6) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 2 * 31 ^ 6 * 37 ^ 1 = 1281948479494683 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 1 * powSum 31 6 * powSum 37 1 = 2448930797068032 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 64 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2448930797068032 < 2 * 1281948479494683) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1281948479494683) (s5 := 2448930797068032) (lo6 := 49) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_1_6_1_p6 hp6 hlo hub)

lemma check_p_1_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 1 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 155115766018856643 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 155115766018856643 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 155115766018856643 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 375712888196847201 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 375712888196847201 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 375712888196847201 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 5418105693 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 10424991744 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 77 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 10424991744 < 2 * 5418105693) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 5418105693) (s5 := 10424991744) (lo6 := 49) (ub6 := 77)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 7417386693717 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 3 * powSum 31 1 * powSum 37 3 = 14282238689280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 78 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 14282238689280 < 2 * 7417386693717) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 7417386693717) (s5 := 14282238689280) (lo6 := 49) (ub6 := 78)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_3_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 11647099534102263231 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 11647099534102263231 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 11647099534102263231 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 167961276483 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 323500525056 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 79 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 323500525056 < 2 * 167961276483) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 167961276483) (s5 := 323500525056) (lo6 := 49) (ub6 := 79)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_3_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 229938987505227 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 3 * powSum 31 2 * powSum 37 3 = 443195719326720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 80 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 443195719326720 < 2 * 229938987505227) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 229938987505227) (s5 := 443195719326720) (lo6 := 49) (ub6 := 80)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_3_2_3_p6 hp6 hlo hub)

lemma check_p_1_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 1 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1706273426207423073 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 1706273426207423073 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 1706273426207423073 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4132841770165319211 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 4132841770165319211 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 4132841770165319211 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 59599162623 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 114682030080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 77 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 114682030080 < 2 * 59599162623) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 59599162623) (s5 := 114682030080) (lo6 := 49) (ub6 := 77)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 81591253630887 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 4 * powSum 31 1 * powSum 37 3 = 157114381209600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 78 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 157114381209600 < 2 * 81591253630887) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 81591253630887) (s5 := 157114381209600) (lo6 := 49) (ub6 := 78)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_4_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 128118094875124895541 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 128118094875124895541 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 128118094875124895541 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 1847574041313 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 4 * powSum 31 2 * powSum 37 1 = 3558726745920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 79 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 3558726745920 < 2 * 1847574041313) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1847574041313) (s5 := 3558726745920) (lo6 := 49) (ub6 := 79)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_4_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 2529328862557497 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 4 * powSum 31 2 * powSum 37 3 = 4875455641910400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := by
        by_contra hgt
        have h6 : 72 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 74 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 76 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2529328862557497 * 72 * 74 * 76 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2529328862557497 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2529328862557497) (s5 := 4875455641910400) (lo6 := 49) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_4_2_3_p6 hp6 hlo hub)

lemma check_p_1_6 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 1 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 206459084571098191833 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 206459084571098191833 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 206459084571098191833 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9872541689337327 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 9872541689337327 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 9872541689337327 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 7211498677383 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 6 * powSum 31 1 * powSum 37 1 = 13876611090432 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 77 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 13876611090432 < 2 * 7211498677383) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 7211498677383) (s5 := 13876611090432) (lo6 := 49) (ub6 := 77)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_6_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 306048792369457137 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 306048792369457137 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 306048792369457137 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 223556458998873 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 6 * powSum 31 2 * powSum 37 1 = 430608587899968 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 79 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 430608587899968 < 2 * 223556458998873) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 223556458998873) (s5 := 430608587899968) (lo6 := 49) (ub6 := 79)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_6_2_1_p6 hp6 hlo hub)

lemma check_p_1_7 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 1 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2271049930282080110163 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 2271049930282080110163 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 2271049930282080110163 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 108597958582710597 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 108597958582710597 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 108597958582710597 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 79326485451213 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 7 * powSum 31 1 * powSum 37 1 = 152642729115648 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 77 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 152642729115648 < 2 * 79326485451213) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 79326485451213) (s5 := 152642729115648) (lo6 := 49) (ub6 := 77)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_7_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3366536716064028507 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 3366536716064028507 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 3366536716064028507 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 2459121048987603 := by norm_num
      have hs : 732 * powSum 7 1 * powSum 11 7 * powSum 31 2 * powSum 37 1 = 4736694687869952 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 72 := by
        by_contra hgt
        have h6 : 73 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 75 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 77 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2459121048987603 * 73 * 75 * 77 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2459121048987603 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2459121048987603) (s5 := 4736694687869952) (lo6 := 49) (ub6 := 72)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t1_7_2_1_p6 hp6 hlo hub)

lemma check_p_2_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 8973639356462781 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 8973639356462781 ≤ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 8973639356462781 = (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 21735456341966367 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 21735456341966367 ≤ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 21735456341966367 = (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 313444131 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 608836608 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 102 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 608836608 < 2 * 313444131) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 313444131) (s5 := 608836608) (lo6 := 49) (ub6 := 102)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 429105015339 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 834106152960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 104 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 834106152960 < 2 * 429105015339) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 429105015339) (s5 := 834106152960) (lo6 := 49) (ub6 := 104)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 673799146600957377 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 673799146600957377 ≤ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 673799146600957377 = (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 9716768061 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 18892960992 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 105 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 18892960992 < 2 * 9716768061) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 9716768061) (s5 := 18892960992) (lo6 := 49) (ub6 := 105)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 13302255475509 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 31 2 * powSum 37 3 = 25883356559040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 108 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 25883356559040 < 2 * 13302255475509) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 13302255475509) (s5 := 25883356559040) (lo6 := 49) (ub6 := 108)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_1_2_3_p6 hp6 hlo hub)

lemma check_p_2_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1085810362131996501 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 1085810362131996501 ≤ 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 1085810362131996501 = (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2629990217377930407 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 2629990217377930407 ≤ 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 2629990217377930407 = (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 37926739851 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 74278066176 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 142 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 74278066176 < 2 * 37926739851) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 37926739851) (s5 := 74278066176) (lo6 := 49) (ub6 := 142)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 51921706856019 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 31 1 * powSum 37 3 = 101760950661120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 147 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 101760950661120 < 2 * 51921706856019) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 51921706856019) (s5 := 101760950661120) (lo6 := 49) (ub6 := 147)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_3_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 81529696738715842617 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 81529696738715842617 ≤ 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 81529696738715842617 = (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 1175728935381 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 2304941241024 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 50 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1175728935381 - 2304941241024)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2304941241024 < 2 * 1175728935381) hdef6)
        have hval : 2304941241024 / (2 * 1175728935381 - 2304941241024) + 1 = 50 := by norm_num
        omega
      have hub6 : p6 ≤ 149 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2304941241024 < 2 * 1175728935381) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1175728935381) (s5 := 2304941241024) (lo6 := 50) (ub6 := 149)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_3_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 1609572912536589 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 31 2 * powSum 37 3 = 3157769500202880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 52 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1609572912536589 - 3157769500202880)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3157769500202880 < 2 * 1609572912536589) hdef6)
        have hval : 3157769500202880 / (2 * 1609572912536589 - 3157769500202880) + 1 = 52 := by norm_num
        omega
      have hub6 : p6 ≤ 83 := by
        by_contra hgt
        have h6 : 84 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 86 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 88 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1609572912536589 * 84 * 86 * 88 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1609572912536589 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1609572912536589) (s5 := 3157769500202880) (lo6 := 52) (ub6 := 83)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_3_2_3_p6 hp6 hlo hub)

lemma check_p_2_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 11943913983451961511 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 11943913983451961511 ≤ 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 11943913983451961511 = (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 28929892391157234477 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 28929892391157234477 ≤ 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 28929892391157234477 = (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 417194138361 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 817109464320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 142 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 817109464320 < 2 * 417194138361) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 417194138361) (s5 := 817109464320) (lo6 := 49) (ub6 := 142)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 571138775416209 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 31 1 * powSum 37 3 = 1119439966118400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 50 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 571138775416209 - 1119439966118400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1119439966118400 < 2 * 571138775416209) hdef6)
        have hval : 1119439966118400 / (2 * 571138775416209 - 1119439966118400) + 1 = 50 := by norm_num
        omega
      have hub6 : p6 ≤ 118 := by
        by_contra hgt
        have h6 : 119 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 121 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 123 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 571138775416209 * 119 * 121 * 123 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 571138775416209 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 571138775416209) (s5 := 1119439966118400) (lo6 := 50) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_4_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17705302037902479 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 17705302037902479 ≤ 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 17705302037902479 = (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 12933018289191 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 31 2 * powSum 37 1 = 25355928064680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 50 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12933018289191 - 25355928064680)
          (deficient_lower_p hp6.pos he6 (by norm_num : 25355928064680 < 2 * 12933018289191) hdef6)
        have hval : 25355928064680 / (2 * 12933018289191 - 25355928064680) + 1 = 50 := by norm_num
        omega
      have hub6 : p6 ≤ 150 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 25355928064680 < 2 * 12933018289191) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 12933018289191) (s5 := 25355928064680) (lo6 := 50) (ub6 := 150)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_4_2_1_p6 hp6 hlo hub)

lemma check_p_2_6 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1445213591997687342831 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 1445213591997687342831 ≤ 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 1445213591997687342831 = (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 69107791825361289 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 69107791825361289 ≤ 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 69107791825361289 = (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 50480490741681 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 31 1 * powSum 37 1 = 98870854019328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 142 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 98870854019328 < 2 * 50480490741681) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 50480490741681) (s5 := 98870854019328) (lo6 := 49) (ub6 := 142)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_6_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2142341546586199959 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 2142341546586199959 ≤ 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 2142341546586199959 = (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 1564895212992111 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 31 2 * powSum 37 1 = 3068086188787272 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 50 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1564895212992111 - 3068086188787272)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3068086188787272 < 2 * 1564895212992111) hdef6)
        have hval : 3068086188787272 / (2 * 1564895212992111 - 3068086188787272) + 1 = 50 := by norm_num
        omega
      have hub6 : p6 ≤ 84 := by
        by_contra hgt
        have h6 : 85 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 87 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 89 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1564895212992111 * 85 * 87 * 89 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1564895212992111 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1564895212992111) (s5 := 3068086188787272) (lo6 := 50) (ub6 := 84)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_6_2_1_p6 hp6 hlo hub)

lemma check_p_2_7 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 17213847342913221 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 17213847342913221 ≤ 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 17213847342913221 = (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 760185710078974179 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 760185710078974179 ≤ 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 760185710078974179 = (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 555285398158491 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 7 * powSum 31 1 * powSum 37 1 = 1087579444948992 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 119 := by
        by_contra hgt
        have h6 : 120 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 122 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 124 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 555285398158491 * 120 * 122 * 124 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 555285398158491 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 555285398158491) (s5 := 1087579444948992) (lo6 := 49) (ub6 := 119)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t2_7_1_1_p6 hp6 hlo hub)

lemma check_p_3_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 62815475495239467 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 62815475495239467 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 62815475495239467 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 152148194393764569 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 152148194393764569 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 152148194393764569 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 2194108917 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 4272537600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 111 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4272537600 < 2 * 2194108917) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2194108917) (s5 := 4272537600) (lo6 := 49) (ub6 := 111)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 3003735107373 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 5853376512000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 114 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 5853376512000 < 2 * 3003735107373) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3003735107373) (s5 := 5853376512000) (lo6 := 49) (ub6 := 114)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4716594026206701639 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 4716594026206701639 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 4716594026206701639 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 68017376427 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 132582182400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 116 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 132582182400 < 2 * 68017376427) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 68017376427) (s5 := 132582182400) (lo6 := 49) (ub6 := 116)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 93115788328563 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 31 2 * powSum 37 3 = 181637589888000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 119 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 181637589888000 < 2 * 93115788328563) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 93115788328563) (s5 := 181637589888000) (lo6 := 49) (ub6 := 119)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_1_2_3_p6 hp6 hlo hub)

lemma check_p_3_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 7600672534923975507 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 7600672534923975507 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 7600672534923975507 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18409931521645512849 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 18409931521645512849 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 18409931521645512849 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 265487178957 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 521249587200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 54 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 265487178957 - 521249587200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 521249587200 < 2 * 265487178957) hdef6)
        have hval : 521249587200 / (2 * 265487178957 - 521249587200) + 1 = 54 := by norm_num
        omega
      have hub6 : p6 ≤ 161 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 521249587200 < 2 * 265487178957) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 265487178957) (s5 := 521249587200) (lo6 := 54) (ub6 := 161)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 363451947992133 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 31 1 * powSum 37 3 = 714111934464000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 56 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 363451947992133 - 714111934464000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 714111934464000 < 2 * 363451947992133) hdef6)
        have hval : 714111934464000 / (2 * 363451947992133 - 714111934464000) + 1 = 56 := by norm_num
        omega
      have hub6 : p6 ≤ 138 := by
        by_contra hgt
        have h6 : 139 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 141 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 143 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 363451947992133 * 139 * 141 * 143 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 363451947992133 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 363451947992133) (s5 := 714111934464000) (lo6 := 56) (ub6 := 138)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_3_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 11267010387756123 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 11267010387756123 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 11267010387756123 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 8230102547667 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 16175026252800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 57 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 8230102547667 - 16175026252800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 16175026252800 < 2 * 8230102547667) hdef6)
        have hval : 16175026252800 / (2 * 8230102547667 - 16175026252800) + 1 = 57 := by norm_num
        omega
      have hub6 : p6 ≤ 171 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 16175026252800 < 2 * 8230102547667) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 8230102547667) (s5 := 16175026252800) (lo6 := 57) (ub6 := 171)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_3_2_1_p6 hp6 hlo hub)

lemma check_p_3_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 83607397884163730577 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 83607397884163730577 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 83607397884163730577 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 202509246738100641339 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 202509246738100641339 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 202509246738100641339 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 2920358968527 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 5734101504000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 54 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2920358968527 - 5734101504000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5734101504000 < 2 * 2920358968527) hdef6)
        have hval : 5734101504000 / (2 * 2920358968527 - 5734101504000) + 1 = 54 := by norm_num
        omega
      have hub6 : p6 ≤ 162 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 5734101504000 < 2 * 2920358968527) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2920358968527) (s5 := 5734101504000) (lo6 := 54) (ub6 := 162)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 3997971427913463 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 31 1 * powSum 37 3 = 7855719060480000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 57 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3997971427913463 - 7855719060480000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 7855719060480000 < 2 * 3997971427913463) hdef6)
        have hval : 7855719060480000 / (2 * 3997971427913463 - 7855719060480000) + 1 = 57 := by norm_num
        omega
      have hub6 : p6 ≤ 61 := by
        by_contra hgt
        have h6 : 62 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 64 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 66 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3997971427913463 * 62 * 64 * 66 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3997971427913463 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3997971427913463) (s5 := 7855719060480000) (lo6 := 57) (ub6 := 61)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_4_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 123937114265317353 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 123937114265317353 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 123937114265317353 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 90531128024337 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 31 2 * powSum 37 1 = 177936337296000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 57 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 90531128024337 - 177936337296000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 177936337296000 < 2 * 90531128024337) hdef6)
        have hval : 177936337296000 / (2 * 90531128024337 - 177936337296000) + 1 = 57 := by norm_num
        omega
      have hub6 : p6 ≤ 171 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 177936337296000 < 2 * 90531128024337) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 90531128024337) (s5 := 177936337296000) (lo6 := 57) (ub6 := 171)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_4_2_1_p6 hp6 hlo hub)

lemma check_p_3_6 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 10954266490944777 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 10954266490944777 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 10954266490944777 = (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 483754542777529023 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 483754542777529023 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 483754542777529023 = (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 353363435191767 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 6 * powSum 31 1 * powSum 37 1 = 693830554521600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 54 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 353363435191767 - 693830554521600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 693830554521600 < 2 * 353363435191767) hdef6)
        have hval : 693830554521600 / (2 * 353363435191767 - 693830554521600) + 1 = 54 := by norm_num
        omega
      have hub6 : p6 ≤ 139 := by
        by_contra hgt
        have h6 : 140 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 142 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 144 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 353363435191767 * 140 * 142 * 144 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 353363435191767 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 353363435191767) (s5 := 693830554521600) (lo6 := 54) (ub6 := 139)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_6_1_1_p6 hp6 hlo hub)

lemma check_p_3_7 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 7 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 120496931400392547 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 120496931400392547 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 120496931400392547 = (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5321299970552819253 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 5321299970552819253 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 5321299970552819253 = (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 3886997787109437 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 7 * powSum 31 1 * powSum 37 1 = 7632136455782400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 54 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3886997787109437 - 7632136455782400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 7632136455782400 < 2 * 3886997787109437) hdef6)
        have hval : 7632136455782400 / (2 * 3886997787109437 - 7632136455782400) + 1 = 54 := by norm_num
        omega
      have hub6 : p6 ≤ 61 := by
        by_contra hgt
        have h6 : 62 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 64 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 66 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3886997787109437 * 62 * 64 * 66 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3886997787109437 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3886997787109437) (s5 := 7632136455782400) (lo6 := 54) (ub6 := 61)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t3_7_1_1_p6 hp6 hlo hub)

lemma check_p_4_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 4 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 439708328466676269 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 439708328466676269 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 439708328466676269 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1065037360756351983 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 1065037360756351983 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 1065037360756351983 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 15358762419 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 29918444544 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 113 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 29918444544 < 2 * 15358762419) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 15358762419) (s5 := 29918444544) (lo6 := 49) (ub6 := 113)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 21026145751611 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 40988269025280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 116 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 40988269025280 < 2 * 21026145751611) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 21026145751611) (s5 := 40988269025280) (lo6 := 49) (ub6 := 116)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 33016158183446911473 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 33016158183446911473 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 33016158183446911473 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 476121634989 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 928406732256 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 117 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 928406732256 < 2 * 476121634989) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 476121634989) (s5 := 928406732256) (lo6 := 49) (ub6 := 117)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 651810518299941 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 31 2 * powSum 37 3 = 1271917223190720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 113 := by
        by_contra hgt
        have h6 : 114 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 116 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 118 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 651810518299941 * 114 * 116 * 118 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 651810518299941 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 651810518299941) (s5 := 1271917223190720) (lo6 := 49) (ub6 := 113)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_1_2_3_p6 hp6 hlo hub)

lemma check_p_4_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 4 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 53204707744467828549 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 53204707744467828549 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 53204707744467828549 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 128869520651518589943 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 128869520651518589943 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 128869520651518589943 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 1858410252699 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 3650050234368 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1858410252699 - 3650050234368)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3650050234368 < 2 * 1858410252699) hdef6)
        have hval : 3650050234368 / (2 * 1858410252699 - 3650050234368) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 164 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 3650050234368 < 2 * 1858410252699) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1858410252699) (s5 := 3650050234368) (lo6 := 55) (ub6 := 164)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 2544163635944931 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 31 1 * powSum 37 3 = 5000568821084160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 57 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2544163635944931 - 5000568821084160)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5000568821084160 < 2 * 2544163635944931) hdef6)
        have hval : 5000568821084160 / (2 * 2544163635944931 - 5000568821084160) + 1 = 57 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := by
        by_contra hgt
        have h6 : 72 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 74 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 76 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2544163635944931 * 72 * 74 * 76 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2544163635944931 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2544163635944931) (s5 := 5000568821084160) (lo6 := 57) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_3_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 78869072714292861 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 78869072714292861 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 78869072714292861 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 57610717833669 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 113265621335232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 58 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 57610717833669 - 113265621335232)
          (deficient_lower_p hp6.pos he6 (by norm_num : 113265621335232 < 2 * 57610717833669) hdef6)
        have hval : 113265621335232 / (2 * 57610717833669 - 113265621335232) + 1 = 58 := by norm_num
        omega
      have hub6 : p6 ≤ 174 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 113265621335232 < 2 * 57610717833669) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 57610717833669) (s5 := 113265621335232) (lo6 := 58) (ub6 := 174)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_3_2_1_p6 hp6 hlo hub)

lemma check_p_4_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 4 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 585251785189146114039 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 585251785189146114039 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 585251785189146114039 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 27985799995394241 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 27985799995394241 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 27985799995394241 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 20442512779689 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 40153045781760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 20442512779689 - 40153045781760)
          (deficient_lower_p hp6.pos he6 (by norm_num : 40153045781760 < 2 * 20442512779689) hdef6)
        have hval : 40153045781760 / (2 * 20442512779689 - 40153045781760) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 165 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 40153045781760 < 2 * 20442512779689) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 20442512779689) (s5 := 40153045781760) (lo6 := 55) (ub6 := 165)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_4_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 867559799857221471 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 867559799857221471 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 867559799857221471 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 633717896170359 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 31 2 * powSum 37 1 = 1245999201915240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 59 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 633717896170359 - 1245999201915240)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1245999201915240 < 2 * 633717896170359) hdef6)
        have hval : 1245999201915240 / (2 * 633717896170359 - 1245999201915240) + 1 = 59 := by norm_num
        omega
      have hub6 : p6 ≤ 114 := by
        by_contra hgt
        have h6 : 115 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 117 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 119 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 633717896170359 * 115 * 117 * 119 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 633717896170359 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 633717896170359) (s5 := 1245999201915240) (lo6 := 59) (ub6 := 114)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_4_2_1_p6 hp6 hlo hub)

lemma check_p_4_6 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 4 * powSum 11 6 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 76679865436613439 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 76679865436613439 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 76679865436613439 = (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3386281799442703161 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 3386281799442703161 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 3386281799442703161 = (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 2473544046342369 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 6 * powSum 31 1 * powSum 37 1 = 4858548458037504 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2473544046342369 - 4858548458037504)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4858548458037504 < 2 * 2473544046342369) hdef6)
        have hval : 4858548458037504 / (2 * 2473544046342369 - 4858548458037504) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := by
        by_contra hgt
        have h6 : 72 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 74 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 76 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2473544046342369 * 72 * 74 * 76 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2473544046342369 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2473544046342369) (s5 := 4858548458037504) (lo6 := 55) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t4_6_1_1_p6 hp6 hlo hub)

lemma check_p_5_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 5 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3077958299266733883 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 3077958299266733883 ≤ 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 3077958299266733883 = (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7455261525294463881 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 7455261525294463881 ≤ 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 7455261525294463881 = (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 107511336933 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 209439793152 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 113 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 209439793152 < 2 * 107511336933) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 107511336933) (s5 := 209439793152) (lo6 := 49) (ub6 := 113)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 147183020261277 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 286932516618240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 116 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 286932516618240 < 2 * 147183020261277) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 147183020261277) (s5 := 286932516618240) (lo6 := 49) (ub6 := 116)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 231113107284128380311 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 231113107284128380311 ≤ 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 231113107284128380311 = (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 3332851444923 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 6499178581248 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 118 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 6499178581248 < 2 * 3332851444923) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3332851444923) (s5 := 6499178581248) (lo6 := 49) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 3 = 4562673628099587 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 31 2 * powSum 37 3 = 8903874656309760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := by
        by_contra hgt
        have h6 : 59 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 61 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 63 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 4562673628099587 * 59 * 61 * 63 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4562673628099587 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 4562673628099587) (s5 := 8903874656309760) (lo6 := 49) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_1_2_3_p6 hp6 hlo hub)

lemma check_p_5_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 5 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 372432954211274799843 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 372432954211274799843 ≤ 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 372432954211274799843 = (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17809145451614517 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 17809145451614517 ≤ 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 17809145451614517 = (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 13008871768893 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 25551654764544 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 13008871768893 - 25551654764544)
          (deficient_lower_p hp6.pos he6 (by norm_num : 25551654764544 < 2 * 13008871768893) hdef6)
        have hval : 25551654764544 / (2 * 13008871768893 - 25551654764544) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 165 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 25551654764544 < 2 * 13008871768893) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 13008871768893) (s5 := 25551654764544) (lo6 := 55) (ub6 := 165)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_3_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 552083509000050027 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 552083509000050027 ≤ 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 552083509000050027 = (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 403275024835683 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 792899786912256 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 59 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 403275024835683 - 792899786912256)
          (deficient_lower_p hp6.pos he6 (by norm_num : 792899786912256 < 2 * 403275024835683) hdef6)
        have hval : 792899786912256 / (2 * 403275024835683 - 792899786912256) + 1 = 59 := by norm_num
        omega
      have hub6 : p6 ≤ 133 := by
        by_contra hgt
        have h6 : 134 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 136 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 138 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 403275024835683 * 134 * 136 * 138 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 403275024835683 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 403275024835683) (s5 := 792899786912256) (lo6 := 59) (ub6 := 133)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_3_2_1_p6 hp6 hlo hub)

lemma check_p_5_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 5 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4096762496324022798273 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 4096762496324022798273 ≤ 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 4096762496324022798273 = (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 195900599967759687 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 195900599967759687 ≤ 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 195900599967759687 = (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 143097589457823 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 281085655726080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 56 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 143097589457823 - 281085655726080)
          (deficient_lower_p hp6.pos he6 (by norm_num : 281085655726080 < 2 * 143097589457823) hdef6)
        have hval : 281085655726080 / (2 * 143097589457823 - 281085655726080) + 1 = 56 := by norm_num
        omega
      have hub6 : p6 ≤ 166 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 281085655726080 < 2 * 143097589457823) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 143097589457823) (s5 := 281085655726080) (lo6 := 56) (ub6 := 166)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t5_4_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6072918599000550297 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 6072918599000550297 ≤ 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 6072918599000550297 = (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · exfalso
      have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 4436025273192513 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 4 * powSum 31 2 * powSum 37 1 = 8722439254249920 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 59 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4436025273192513 - 8722439254249920)
          (deficient_lower_p hp6.pos he6 (by norm_num : 8722439254249920 < 2 * 4436025273192513) hdef6)
        have hval : 8722439254249920 / (2 * 4436025273192513 - 8722439254249920) + 1 = 59 := by norm_num
        omega
      have h6 : 59 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 61 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 63 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4436025273192513 * 59 * 61 * 63 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4436025273192513 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_6_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 6 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 21545708094867137181 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 21545708094867137181 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 21545708094867137181 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 52186830677061247167 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 52186830677061247167 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 52186830677061247167 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 752579358531 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 1466089233408 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 113 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1466089233408 < 2 * 752579358531) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 752579358531) (s5 := 1466089233408) (lo6 := 49) (ub6 := 113)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 1030281141828939 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 2008542249768960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 97 := by
        by_contra hgt
        have h6 : 98 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 100 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 102 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1030281141828939 * 98 * 100 * 102 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1030281141828939 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1030281141828939) (s5 := 2008542249768960) (lo6 := 49) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 31938715396697109 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 31938715396697109 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 31938715396697109 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 23329960114461 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 45494581524192 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 118 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 45494581524192 < 2 * 23329960114461) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 23329960114461) (s5 := 45494581524192) (lo6 := 49) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_1_2_1_p6 hp6 hlo hub)

lemma check_p_6_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 6 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2607030679478923598901 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 2607030679478923598901 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 2607030679478923598901 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 124664018161301619 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 124664018161301619 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 124664018161301619 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 91062102382251 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 178862886475776 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 91062102382251 - 178862886475776)
          (deficient_lower_p hp6.pos he6 (by norm_num : 178862886475776 < 2 * 91062102382251) hdef6)
        have hval : 178862886475776 / (2 * 91062102382251 - 178862886475776) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 165 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 178862886475776 < 2 * 91062102382251) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 91062102382251) (s5 := 178862886475776) (lo6 := 55) (ub6 := 165)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_3_1_1_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3864584563000350189 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 3864584563000350189 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 3864584563000350189 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 2822925173849781 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 3 * powSum 31 2 * powSum 37 1 = 5550338945951424 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 59 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2822925173849781 - 5550338945951424)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5550338945951424 < 2 * 2822925173849781) hdef6)
        have hval : 5550338945951424 / (2 * 2822925173849781 - 5550338945951424) + 1 = 59 := by norm_num
        omega
      have hub6 : p6 ≤ 68 := by
        by_contra hgt
        have h6 : 69 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 71 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 73 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2822925173849781 * 69 * 71 * 73 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2822925173849781 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2822925173849781) (s5 := 5550338945951424) (lo6 := 59) (ub6 := 68)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_3_2_1_p6 hp6 hlo hub)

lemma check_p_6_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 6 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 31052176912347591 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 31052176912347591 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 31052176912347591 = (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1371304199774317809 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 1371304199774317809 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 1371304199774317809 = (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 1001683126204761 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 1967613925336320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 56 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1001683126204761 - 1967613925336320)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1967613925336320 < 2 * 1001683126204761) hdef6)
        have hval : 1967613925336320 / (2 * 1001683126204761 - 1967613925336320) + 1 = 56 := by norm_num
        omega
      have hub6 : p6 ≤ 97 := by
        by_contra hgt
        have h6 : 98 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 100 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 102 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1001683126204761 * 98 * 100 * 102 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1001683126204761 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1001683126204761) (s5 := 1967613925336320) (lo6 := 56) (ub6 := 97)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t6_4_1_1_p6 hp6 hlo hub)

lemma check_p_7_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 7 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 6 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 6 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 150819956664069960267 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 150819956664069960267 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 150819956664069960267 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2) * 31 ^ 6 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl | rfl
  · by_cases heb_cut : 6 ≤ eb
    · exfalso
      have hb : 37 ^ 6 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 365307814739428730169 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 365307814739428730169 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 365307814739428730169 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 ∨ eb = 3 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 5268055509717 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 10262635315200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 113 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 10262635315200 < 2 * 5268055509717) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 5268055509717) (s5 := 10262635315200) (lo6 := 49) (ub6 := 113)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t7_1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 3 = 7211967992802573 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 31 1 * powSum 37 3 = 14059810381824000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 49 := by
        by_contra hgt
        have h6 : 50 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 52 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 54 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 7211967992802573 * 50 * 52 * 54 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7211967992802573 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 7211967992802573) (s5 := 14059810381824000) (lo6 := 49) (ub6 := 49)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t7_1_1_3_p6 hp6 hlo hub)
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 223571007776879763 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 223571007776879763 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ eb := by
          rw [show 223571007776879763 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 31 ^ 2 * 37 ^ 1 = 163309720801227 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 31 2 * powSum 37 1 = 318462402124800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 118 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 318462402124800 < 2 * 163309720801227) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 163309720801227) (s5 := 318462402124800) (lo6 := 49) (ub6 := 118)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t7_1_2_1_p6 hp6 hlo hub)

lemma check_p_7_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 7 * powSum 11 3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 19760476216948467 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 19760476216948467 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 19760476216948467 = (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 872648127129111333 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 872648127129111333 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 872648127129111333 = (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 637434716675757 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 3 * powSum 31 1 * powSum 37 1 = 1252041508454400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 55 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 637434716675757 - 1252041508454400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1252041508454400 < 2 * 637434716675757) hdef6)
        have hval : 1252041508454400 / (2 * 637434716675757 - 1252041508454400) + 1 = 55 := by norm_num
        omega
      have hub6 : p6 ≤ 114 := by
        by_contra hgt
        have h6 : 115 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 117 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 119 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 637434716675757 * 115 * 117 * 119 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 637434716675757 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 637434716675757) (s5 := 1252041508454400) (lo6 := 55) (ub6 := 114)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t7_3_1_1_p6 hp6 hlo hub)

lemma check_p_7_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (_hdef7 : 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (_hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (_hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (_hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (_hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (_hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 7 * powSum 11 4 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 217365238386433137 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 217365238386433137 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 217365238386433137 = (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9599129398420224663 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 9599129398420224663 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 9599129398420224663 = (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · exfalso
      have hw : 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 7011781883433327 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 4 * powSum 31 1 * powSum 37 1 = 13773311812608000 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 56 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7011781883433327 - 13773311812608000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 13773311812608000 < 2 * 7011781883433327) hdef6)
        have hval : 13773311812608000 / (2 * 7011781883433327 - 13773311812608000) + 1 = 56 := by norm_num
        omega
      have h6 : 56 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 58 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 60 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7011781883433327 * 56 * 58 * 60 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7011781883433327 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_10_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6) (heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6)
    (hn_eq : n = 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hnot37_s7 : ¬ 37 ∣ 732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 10 * powSum 11 1 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases hea_cut : 2 ≤ ea
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have ha : 31 ^ 2 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_cut
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb_ge) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 56015234234820861 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      have hm : 56015234234820861 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
        rw [show 56015234234820861 = (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2) * 31 ^ 2 * 37 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl <;> omega
  rcases hea_act with rfl
  · by_cases heb_cut : 3 ≤ eb
    · exfalso
      have hb : 37 ^ 3 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_cut
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2473705021531282539 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 2473705021531282539 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ eb := by
          rw [show 2473705021531282539 = (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1) * 37 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have heb_act : eb = 1 := by rcases heb_or with rfl | rfl | rfl <;> omega
    rcases heb_act with rfl
    · have hw : 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 31 ^ 1 * 37 ^ 1 = 1806943039832931 := by norm_num
      have hs : 732 * powSum 7 10 * powSum 11 1 * powSum 31 1 * powSum 37 1 = 3520084521950208 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7; rw [hw] at hn_eq
      have hlo6 : 49 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 80 := by
        by_contra hgt
        have h6 : 81 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 83 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 85 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1806943039832931 * 81 * 83 * 85 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1806943039832931 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1806943039832931) (s5 := 3520084521950208) (lo6 := 49) (ub6 := 80)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
        (fun hlo hub => ok_t10_1_1_1_p6 hp6 hlo hub)


lemma check_all_tuples {n w7 s7 e2 e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (he2_big : ¬ 11 ≤ e2) (he3_big : ¬ 9 ≤ e3) (hea_big : ¬ 7 ≤ ea) (heb_big : ¬ 7 ≤ eb)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 732 * powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 732 * powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb))
    (hdef6 : 732 * powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot13_s7 : ¬ 13 ∣ s7)
    (hnot31_s7 : ¬ 31 ∣ s7) (hnot37_s7 : ¬ 37 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 37 ∣ powSum 7 8 := ⟨181773, by simp only [powSum]⟩
    exact hnot37_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have hea_ne3 : ea ≠ 3 := by
    rintro rfl; have hq : 13 ∣ powSum 31 3 := ⟨2368, by simp only [powSum]⟩
    exact hnot13_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have hea_ne4 : ea ≠ 4 := by
    rintro rfl; have hq : 11 ∣ powSum 31 4 := ⟨86755, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have hea_ne5 : ea ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 31 5 := ⟨4226208, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have heb_ne2 : eb ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 37 2 := ⟨201, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have heb_ne4 : eb ≠ 4 := by
    rintro rfl; have hq : 11 ∣ powSum 37 4 := ⟨175111, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have heb_ne5 : eb ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 37 5 := ⟨10181454, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 10 := split_e2 he2 he2_big he2_ne8 he2_ne9
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  have hea_or : ea = 1 ∨ ea = 2 ∨ ea = 6 := split_ea hea hea_big hea_ne3 hea_ne4 hea_ne5
  have heb_or : eb = 1 ∨ eb = 3 ∨ eb = 6 := split_eb heb heb_big heb_ne2 heb_ne4 heb_ne5
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he3_or with rfl | rfl | rfl | rfl | rfl
    · exact check_p_1_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_1_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_1_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_1_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_1_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · rcases he3_or with rfl | rfl | rfl | rfl | rfl
    · exact check_p_2_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_2_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_2_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_2_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_2_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · rcases he3_or with rfl | rfl | rfl | rfl | rfl
    · exact check_p_3_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_3_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_3_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_3_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_3_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · by_cases he3_cut : 7 ≤ e3
    · exfalso
      have h3 : 11 ^ 7 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
      have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 27208984509766059 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 27208984509766059 ≤ 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
          rw [show 27208984509766059 = (3 * 7 ^ 4) * 11 ^ 7 * 13 ^ 2 * 31 * 37 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha) hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl | rfl
    · exact check_p_4_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_4_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_4_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_4_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · by_cases he3_cut : 6 ≤ e3
    · exfalso
      have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
      have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17314808324396583 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 17314808324396583 ≤ 3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
          rw [show 17314808324396583 = (3 * 7 ^ 5) * 11 ^ 6 * 13 ^ 2 * 31 * 37 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha) hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl
    · exact check_p_5_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_5_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_5_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · by_cases he3_cut : 6 ≤ e3
    · exfalso
      have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
      have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 121203658270776081 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 121203658270776081 ≤ 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
          rw [show 121203658270776081 = (3 * 7 ^ 6) * 11 ^ 6 * 13 ^ 2 * 31 * 37 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha) hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl
    · exact check_p_6_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_6_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_6_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · by_cases he3_cut : 6 ≤ e3
    · exfalso
      have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
      have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 848425607895432567 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 848425607895432567 ≤ 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
          rw [show 848425607895432567 = (3 * 7 ^ 7) * 11 ^ 6 * 13 ^ 2 * 31 * 37 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha) hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl | rfl | rfl
    · exact check_p_7_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_7_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
    · exact check_p_7_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7
  · by_cases he3_cut : 3 ≤ e3
    · exfalso
      have h3 : 11 ^ 3 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
      have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
      have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
      have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 218640107819784651 * 49 * 51 * 53 ≤ n := by
        rw [hn_eq]
        have hm : 218640107819784651 ≤ 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb := by
          rw [show 218640107819784651 = (3 * 7 ^ 10) * 11 ^ 3 * 13 ^ 2 * 31 * 37 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha) hb
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have he3_act : e3 = 1 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases he3_act with rfl
    · exact check_p_10_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot31_s7 hnot37_s7

/- ## Section 5: `CovBad BAD39039` lifting across `7^(e2-1)`, `11^(e3-1)`, `31^ea`, `37^eb`, `p6^e6`, `p7^e7` -/

lemma coprime_39039e_gt13 {q : ℕ} (e2 e3 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w5_gt_pb {q : ℕ} (e2 e3 ea eb : ℕ) (hq : q.Prime) (hqpb : 37 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_39039e_gt13 e2 e3 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq (by omega)))
    (coprime_pow_prime_of_lt (by norm_num) hq hqpb)

lemma covBad_of_w7 {n e2 e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7) U7 ∧
      79 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w4 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 31202
  have he2_1 : 1 ≤ e2 := by omega
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_39039_e7_e11 e2 e3 he2_1 he3
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (by decide)
  have hU4_ge : 31202 ≤ U4 := by
    have h7p : 7 ^ 0 ≤ 7 ^ (e2 - 1) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have h11p : 1 ≤ 11 ^ (e3 - 1) := pow_pos (by decide : 0 < 11) (e3 - 1)
    have h1 : 7 ^ 0 * 1 * 31202 ≤ U4 :=
      Nat.mul_le_mul_right 31202 (Nat.mul_le_mul h7p h11p)
    have h2 : 31202 = 7 ^ 0 * 1 * 31202 := by norm_num
    rw [h2]; exact h1
  have hrat4 : 79 * w4 ≤ 100 * U4 := by
    have hbase : 79 * 39039 ≤ 100 * 31202 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 39039 = w4 := by
      have h7 : 7 ^ (e2 - 1) * 7 ^ 1 = 7 ^ e2 := by rw [← pow_add, Nat.sub_add_cancel he2_1]
      have h11 : 11 ^ (e3 - 1) * 11 ^ 1 = 11 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 39039
          = 3 * (7 ^ (e2 - 1) * 7 ^ 1) * (11 ^ (e3 - 1) * 11 ^ 1) * 13 ^ 2 := by ring
        _ = w4 := by rw [h7, h11]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * (79 * 39039) = 79 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * (100 * 31202) = 100 * U4 by dsimp only [U4]; ring]
  have hpa_pr : Nat.Prime 31 := by norm_num
  have hcov_a := covBad_lift_new_prime_pow hpa_pr hw4_pos
    (coprime_39039e_gt13 e2 e3 hpa_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 31 + 30 ≤ U4) ea
  set wa := w4 * 31 ^ ea
  set Ua := 31 ^ ea * U4
  have hwa_pos : 0 < wa := Nat.mul_pos hw4_pos (pow_pos (by decide) ea)
  have hap : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
  have hUa_ge : 31 * 31202 ≤ Ua := Nat.mul_le_mul hap hU4_ge
  have hrat_a : 79 * wa ≤ 100 * Ua := by
    have h1 := Nat.mul_le_mul_left (31 ^ ea) hrat4
    linarith only [h1, show 31 ^ ea * (79 * w4) = 79 * wa by dsimp [wa]; ring,
      show 31 ^ ea * (100 * U4) = 100 * Ua by dsimp [Ua]; ring]
  have hpb_pr : Nat.Prime 37 := by norm_num
  have hcop_ab : Nat.Coprime wa 37 :=
    Nat.Coprime.mul_left (coprime_39039e_gt13 e2 e3 hpb_pr (by norm_num))
      (coprime_pow_prime_of_lt hpa_pr hpb_pr (by norm_num))
  have hcov5 := covBad_lift_new_prime_pow hpb_pr hwa_pos hcop_ab hcov_a
    bad_le_39039 bad_run_39039 (by linarith only [hUa_ge] : (2 + 1) * 37 + 30 ≤ Ua) eb
  set w5 := wa * 37 ^ eb
  set U5 := 37 ^ eb * Ua
  have hw5_pos : 0 < w5 := Nat.mul_pos hwa_pos (pow_pos (by decide) eb)
  have hrat5 : 79 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (37 ^ eb) hrat_a
    linarith only [h1, show 37 ^ eb * (79 * wa) = 79 * w5 by dsimp [w5]; ring,
      show 37 ^ eb * (100 * Ua) = 100 * U5 by dsimp [U5]; ring]
  have hbp : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
  have hw5_ge : 44777733 ≤ w5 := by
    have h2p : 7 ^ 1 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h1 : 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 * 37 ≤ w5 := by
      dsimp only [w5, wa, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p)) hap) hbp
    have h2 : 44777733 = 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 * 37 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 35788694 ≤ U5 := by
    have h1 : 37 * (31 * 31202) ≤ U5 := Nat.mul_le_mul hbp hUa_ge
    have h2 : 35788694 = 37 * (31 * 31202) := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e2 e3 ea eb hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea eb hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 29000 := by
    by_contra hge
    have hge' : 29000 ≤ p6 := not_lt.mp hge
    have h1 : 29000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 29000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 29000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 44777733 * 29000 * 29000 * 29000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (2 + 1) * p6 + 30 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_39039 bad_run_39039 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 79 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (79 * w5) = 79 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 2194108917 ≤ w6 := by
    have h1 : 44777733 * 49 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 2194108917 = 44777733 * 49 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 680000 := by
    by_contra hge
    have hge' : 680000 ≤ p7 := not_lt.mp hge
    have h1 : 680000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 680000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 2194108917 * 680000 * 680000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 30 ≤ U6 := by linarith only [hw6_ge, hrat6, hp7_lt]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_39039 bad_run_39039 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 79 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (79 * w6) = 79 * (w6 * p7 ^ e7) by ring,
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

lemma d7_eq6_of_le7 {w s : ℕ} (hodd : Odd w) (h3w : 3 ∣ w) (h12s : 12 ∣ s)
    (hdef : s < 2 * w) (hle : ¬ 8 ≤ 2 * w - s) : 2 * w - s = 6 := by
  rcases hodd with ⟨k, hk⟩; rcases h3w with ⟨a, ha⟩; rcases h12s with ⟨m, hm⟩; omega

lemma excess_mod12_of_odd {n sn : ℕ} (hodd : Odd n) (h3n : 3 ∣ n) (h12s : 12 ∣ sn)
    (hlt : 2 * n < sn) : (sn - 2 * n) % 12 = 6 := by
  rcases hodd with ⟨k, hk⟩; rcases h3n with ⟨a, ha⟩; rcases h12s with ⟨m, hm⟩; omega

lemma lt_div4_of_mul8 {w d p : ℕ} (hd : 8 ≤ d) (hlt : d * p < 2 * w) : 4 * p < w := by
  have h1 : 8 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

/- ## Section 6: Main assembly for `39039_31_37` -/

lemma main_factored {n e2 e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 49 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he2_big : 11 ≤ e2
  · exfalso
    have h2 : 7 ^ 11 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 11 * 11 * 13 ^ 2 * 31 * 37 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he3_big : 9 ≤ e3
  · exfalso
    have h2 : 7 ^ 1 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 2 * 31 * 37 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases hea_big : 7 ≤ ea
  · exfalso
    have h2 : 7 ^ 1 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 31 ^ 7 ≤ 31 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 31) hea_big
    have hb : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 ^ 7 * 37 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases heb_big : 7 ≤ eb
  · exfalso
    have h2 : 7 ^ 1 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
    have hb : 37 ^ 7 ≤ 37 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 37) heb_big
    have h6 : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 53 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 * 37 ^ 7 * 49 * 51 * 53 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea * 37 ^ eb
  set s5 := 732 * powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (by decide)) (pow_pos (by decide) ea)) (pow_pos (by decide) eb)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e2 e3 ea eb hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea eb hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea eb hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hpa_pr : Nat.Prime 31 := by norm_num
  have hpb_pr : Nat.Prime 37 := by norm_num
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime 3 (7 ^ e2) := ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3) (13 ^ 2) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 2
    have hc4 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2) (31 ^ ea) :=
      (coprime_39039e_gt13 e2 e3 hpa_pr (by norm_num)).pow_right ea
    have hc5 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 31 ^ ea) (37 ^ eb) :=
      (Nat.Coprime.mul_left (coprime_39039e_gt13 e2 e3 hpb_pr (by norm_num))
        (coprime_pow_prime_of_lt hpa_pr hpb_pr (by norm_num))).pow_right eb
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc5, sigma_mul_coprime hc4, sigma_mul_coprime hc3,
      sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    have h13 : sigma 1 (13 ^ 2) = 183 := by have := (powSum_eq_sigma (by decide : Nat.Prime 13) 2).symm; simpa [powSum] using this
    rw [h3, h13, ← powSum_eq_sigma (by decide : Nat.Prime 7), ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma hpa_pr, ← powSum_eq_sigma hpb_pr]
    ring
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
  have h3_w7 : 3 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _) _) _
  have h7_w7 : 7 ∣ w7 := by
    have hd : 7 ∣ 7 ^ e2 := dvd_pow_self 7 (by omega)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h13_w7 : 13 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (⟨13, by norm_num⟩ : 13 ∣ 13 ^ 2) _) _) _) _) _
  have h31_w7 : 31 ∣ w7 := by
    have hd : 31 ∣ 31 ^ ea := dvd_pow_self 31 (Nat.ne_of_gt hea)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h37_w7 : 37 ∣ w7 := by
    have hd : 37 ∣ 37 ^ eb := dvd_pow_self 37 (Nat.ne_of_gt heb)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have h3_odd : Odd 3 := ⟨1, by norm_num⟩
    have h7_odd : Odd 7 := ⟨3, by norm_num⟩
    have h11_odd : Odd 11 := ⟨5, by norm_num⟩
    have h13_odd : Odd (13 ^ 2) := ⟨84, by norm_num⟩
    have hpa_odd : Odd 31 := ⟨15, by norm_num⟩
    have hpb_odd : Odd 37 := ⟨18, by norm_num⟩
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((h3_odd.mul h7_odd.pow).mul h11_odd.pow).mul h13_odd).mul hpa_odd.pow).mul hpb_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow)
  have h12_s7 : 12 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨61, by norm_num⟩ : 12 ∣ 732) _) _) _) _) _) _
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_6 : 2 * w7 - s7 = 6 := d7_eq6_of_le7 hodd_w7 h3_w7 h12_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 6 → ¬ q ∣ s7 := by
      intro q hqw hq6 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rw [hd7_6] at hqd; exact hq6 hqd
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea heb he2_big he3_big hea_big heb_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h7_w7 (by norm_num))
      (hnot_dvd h11_w7 (by norm_num))
      (hnot_dvd h13_w7 (by norm_num))
      (hnot_dvd h31_w7 (by norm_num))
      (hnot_dvd h37_w7 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he2 he3 hea heb hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 111899554767 ≤ w7 := by
    have h2p : 7 ^ 1 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have hap : 31 ≤ 31 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 31
    have hbp : 37 ≤ 37 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 37
    have h6p : 49 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 51 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 * 37 * 49 * 51 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p)) hap) hbp) h6p) h7p
    have h2 : 111899554767 = 3 * 7 ^ 1 * 11 * 13 ^ 2 * 31 * 37 * 49 * 51 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 79 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 30 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_39039 bad_run_39039 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 79 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (79 * w7) = 79 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD39039 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h3_n : 3 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h3_w7 _
    have h12_sn : 12 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h12_s7 _
    have hE_mod12 : E % 12 = 6 :=
      excess_mod12_of_odd hodd_n h3_n h12_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    have hE_cases : E = 6 ∨ E = 30 := by
      simp only [BAD39039, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · exact Or.inl h
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · exact Or.inr h
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 6 → ¬ q ∣ 30 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq6 hq30 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h6 | h30
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h30] at hqE; exact hq30 hqE
    have hnot7_sn := hnot_sn h7_w7 (by norm_num) (by norm_num)
    have hnot11_sn := hnot_sn h11_w7 (by norm_num) (by norm_num)
    have hnot13_sn := hnot_sn h13_w7 (by norm_num) (by norm_num)
    have hnot31_sn := hnot_sn h31_w7 (by norm_num) (by norm_num)
    have hnot37_sn := hnot_sn h37_w7 (by norm_num) (by norm_num)
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea heb he2_big he3_big hea_big heb_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot31_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot37_sn (dvd_mul_of_dvd_left h _))
    have hs7_30 : 30 < s7 := by
      have hpos : 1 ≤ powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 7 e2) (powSum_pos 11 e3))
          (powSum_pos 31 ea)) (powSum_pos 37 eb)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 732 * (powSum 7 e2 * powSum 11 e3 * powSum 31 ea * powSum 37 eb * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    have hkill8 : hasKill39039 (powSum p8 e8) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot13_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot31_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot37_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_30 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, _, hx4e⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨x6, xs6, ⟨_, hx6p, hx6_le, _⟩, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  dsimp only at hx2_le hx3_le hx5_le hx6_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  have he4 : x4.2 = 2 := (hx4e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 2 * 31 ^ x5.2 * 37 ^ x6.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p,
        he1, he4]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx2_le hx3_le hx5_le hx6_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox39039_31_37

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.OddWeirdBox39039_31_37.main
