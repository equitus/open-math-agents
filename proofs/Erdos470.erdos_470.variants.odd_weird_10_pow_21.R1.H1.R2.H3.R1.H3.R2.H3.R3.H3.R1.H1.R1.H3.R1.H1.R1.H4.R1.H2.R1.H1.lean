import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1.H1`

Proves `closes [(3, 1, true), (7, 2, false), (11, 1, false), (13, 2, true), (17, 1, false)] 53 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `39039 = 3 * 7 * 11 * 13^2`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`,
   `step = 2`, `U = 31202`, `79 * 39039 ≤ 100 * 31202`), lifted across `7^(e2-1)` via
   `ModCover(39039, 7) = [1, 3, 11, 13]` (sum 28), across `11^(e3-1)` via
   `ModCover(39039, 11) = [1, 3, 7, 13]` (sum 24), and unconditionally across `17^ea`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {6, 30}` checker:** Across the 104 surviving exponent tuples
   (with `7, 11, 13, 17 ∤ s`), proving `4 * p8 < w7` (`3 * p8 + 30 ≤ U7`) and eliminating `E ∈ {6, 30}`.
-/

namespace OMA.OddWeirdConn39039_7sq_17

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
  Nat.beq (s % 17) 0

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
    checkB7Loop w6 s6 lo7 ub7 30 b7_0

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
  else checkP6Pow w5 s5 p6 8 p6 (p6 + 1)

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
    (h17 : s % 17 ≠ 0) :
    hasKill39039 s = false := by
  simp only [hasKill39039, beq_false h7, beq_false h11, beq_false h13,
    beq_false h17, Bool.false_or]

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
  have hp7_chk := checkB7Loop_sound 30 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor43 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor43_false_of_prime hp7 hp7_43]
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
    (hlo6_ge : 43 < lo6)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7 : ¬ 7 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot11 : ¬ 11 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot13 : ¬ 13 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot17 : ¬ 17 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot17 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot17 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `39039_7sq_17_conn` -/

theorem ok_t2_1_1_0 : checkBoxB6 4645641 9012384 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 4645641 9012384 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_0 _ hr

theorem ok_t2_1_2_0 : checkBoxB6 78975897 153711216 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 78975897 153711216 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_2_0 _ hr

theorem ok_t2_1_3_0 : checkBoxB6 1342590249 2613591360 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1342590249 2613591360 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_3_0 _ hr

theorem ok_t2_1_4_0 : checkBoxB6 22824034233 44431553808 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 22824034233 44431553808 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_4_0 _ hr

theorem ok_t2_1_6_0 : checkBoxB6 6596145893337 12840728062896 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 6596145893337 12840728062896 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_6_0 _ hr

theorem ok_t2_1_7_0 : checkBoxB6 112134480186729 218292377569920 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_7_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 112134480186729 218292377569920 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_7_0 _ hr

theorem ok_t2_1_8_0 : checkBoxB6 1906286163174393 3710970419189328 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_8_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1906286163174393 3710970419189328 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_8_0 _ hr

theorem ok_t2_3_1_0 : checkBoxB6 562122561 1099510848 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 562122561 1099510848 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_0 _ hr

theorem ok_t2_3_2_0 : checkBoxB6 9556083537 18752768352 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 9556083537 18752768352 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_2_0 _ hr

theorem ok_t2_3_3_0 : checkBoxB6 162453420129 318858145920 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 162453420129 318858145920 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_0 _ hr

theorem ok_t2_3_4_0 : checkBoxB6 2761708142193 5420649564576 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2761708142193 5420649564576 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_4_0 _ hr

theorem ok_t2_3_6_0 : checkBoxB6 798133653093777 1566568823673312 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 798133653093777 1566568823673312 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_6_0 _ hr

theorem ok_t2_4_1_0 : checkBoxB6 6183348171 12095370360 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 6183348171 12095370360 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_0 _ hr

theorem ok_t2_4_2_0 : checkBoxB6 105116918907 206293261140 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 105116918907 206293261140 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_2_0 _ hr

theorem ok_t2_4_3_0 : checkBoxB6 1786987621419 3507657404400 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1786987621419 3507657404400 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_0 _ hr

theorem ok_t2_4_4_0 : checkBoxB6 30378789564123 59630847839820 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 30378789564123 59630847839820 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_4_0 _ hr

theorem ok_t2_6_1_0 : checkBoxB6 748185128691 1463548825944 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 748185128691 1463548825944 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_0 _ hr

theorem ok_t2_6_2_0 : checkBoxB6 12719147187747 24961638309156 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 12719147187747 24961638309156 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_2_0 _ hr

theorem ok_t2_6_3_0 : checkBoxB6 216225502191699 424429159523760 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 216225502191699 424429159523760 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_3_0 _ hr

theorem ok_t2_6_4_0 : checkBoxB6 3675833537258883 7215377020172028 53 62 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 62) :
    checkP6 3675833537258883 7215377020172028 53 62 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_4_0 _ hr

theorem ok_t2_7_1_0 : checkBoxB6 8230036415601 16099037836416 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 8230036415601 16099037836416 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_0 _ hr

theorem ok_t2_7_2_0 : checkBoxB6 139910619065217 274578034209984 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 139910619065217 274578034209984 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_2_0 _ hr

theorem ok_t2_7_3_0 : checkBoxB6 2378480524108689 4668720972560640 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2378480524108689 4668720972560640 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_3_0 _ hr

theorem ok_t2_9_1_0 : checkBoxB6 995834406287721 1947983587218720 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_9_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 995834406287721 1947983587218720 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_9_1_0 _ hr

theorem ok_t3_1_1_0 : checkBoxB6 32519487 63244800 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 32519487 63244800 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_0 _ hr

theorem ok_t3_1_2_0 : checkBoxB6 552831279 1078675200 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 552831279 1078675200 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_0 _ hr

theorem ok_t3_1_3_0 : checkBoxB6 9398131743 18340992000 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 9398131743 18340992000 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_3_0 _ hr

theorem ok_t3_1_4_0 : checkBoxB6 159768239631 311800377600 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 159768239631 311800377600 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_0 _ hr

theorem ok_t3_1_6_0 : checkBoxB6 46173021253359 90110372371200 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 46173021253359 90110372371200 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_0 _ hr

theorem ok_t3_1_7_0 : checkBoxB6 784941361307103 1531876333824000 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_7_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 784941361307103 1531876333824000 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_7_0 _ hr

theorem ok_t3_3_1_0 : checkBoxB6 3934857927 7715865600 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 3934857927 7715865600 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_0 _ hr

theorem ok_t3_3_2_0 : checkBoxB6 66892584759 131598374400 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 66892584759 131598374400 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_2_0 _ hr

theorem ok_t3_3_3_0 : checkBoxB6 1137173940903 2237601024000 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1137173940903 2237601024000 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_3_0 _ hr

theorem ok_t3_3_4_0 : checkBoxB6 19331956995351 38039646067200 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 19331956995351 38039646067200 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_0 _ hr

theorem ok_t3_4_1_0 : checkBoxB6 43283437197 84879792000 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 43283437197 84879792000 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_0 _ hr

theorem ok_t3_4_2_0 : checkBoxB6 735818432349 1447672008000 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 735818432349 1447672008000 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_2_0 _ hr

theorem ok_t3_4_3_0 : checkBoxB6 12508913349933 24615139680000 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 12508913349933 24615139680000 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_3_0 _ hr

theorem ok_t3_4_4_0 : checkBoxB6 212651526948861 418462090104000 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 212651526948861 418462090104000 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_4_0 _ hr

theorem ok_t3_6_1_0 : checkBoxB6 5237295900837 10270518076800 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 5237295900837 10270518076800 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_1_0 _ hr

theorem ok_t3_6_2_0 : checkBoxB6 89034030314229 175169391643200 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 89034030314229 175169391643200 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_2_0 _ hr

theorem ok_t3_6_3_0 : checkBoxB6 1513578515341893 2978450242272000 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1513578515341893 2978450242272000 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_3_0 _ hr

theorem ok_t3_7_1_0 : checkBoxB6 57610254909207 112975704115200 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 57610254909207 112975704115200 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_7_1_0 _ hr

theorem ok_t3_7_2_0 : checkBoxB6 979374333456519 1926863397964800 61 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_7_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 979374333456519 1926863397964800 61 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_7_2_0 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 227636409 442871712 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 227636409 442871712 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr

theorem ok_t4_1_2_0 : checkBoxB6 3869818953 7553423088 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 3869818953 7553423088 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_0 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 65786922201 128432796480 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 65786922201 128432796480 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr

theorem ok_t4_1_4_0 : checkBoxB6 1118377677417 2183382144144 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1118377677417 2183382144144 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_0 _ hr

theorem ok_t4_1_6_0 : checkBoxB6 323211148773513 630997882529328 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 323211148773513 630997882529328 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_0 _ hr

theorem ok_t4_1_7_0 : checkBoxB6 5494589529149721 10726964027602560 53 54 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_7_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 54) :
    checkP6 5494589529149721 10726964027602560 53 54 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_7_0 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 27544005489 54030348864 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 27544005489 54030348864 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr

theorem ok_t4_3_2_0 : checkBoxB6 468248093313 921517616736 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 468248093313 921517616736 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_2_0 _ hr

theorem ok_t4_3_3_0 : checkBoxB6 7960217586321 15668801170560 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 7960217586321 15668801170560 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_3_0 _ hr

theorem ok_t4_3_4_0 : checkBoxB6 135323698967457 266372621585568 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 135323698967457 266372621585568 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_4_0 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 302984060379 594370743480 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 302984060379 594370743480 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr

theorem ok_t4_4_2_0 : checkBoxB6 5150729026443 10137323236020 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 5150729026443 10137323236020 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_2_0 _ hr

theorem ok_t4_4_3_0 : checkBoxB6 87562393449531 172367515609200 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 87562393449531 172367515609200 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_3_0 _ hr

theorem ok_t4_4_4_0 : checkBoxB6 1488560688642027 2930280785953260 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1488560688642027 2930280785953260 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_4_0 _ hr

theorem ok_t4_6_1_0 : checkBoxB6 36661071305859 71919302832792 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 36661071305859 71919302832792 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_0 _ hr

theorem ok_t4_6_2_0 : checkBoxB6 623238212199603 1226623664981508 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 623238212199603 1226623664981508 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_2_0 _ hr

theorem ok_t4_7_1_0 : checkBoxB6 403271784364449 791112368066688 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 403271784364449 791112368066688 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_7_1_0 _ hr

theorem ok_t5_1_1_0 : checkBoxB6 1593454863 3100260096 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1593454863 3100260096 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_0 _ hr

theorem ok_t5_1_2_0 : checkBoxB6 27088732671 52876658304 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 27088732671 52876658304 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_2_0 _ hr

theorem ok_t5_1_3_0 : checkBoxB6 460508455407 899075427840 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 460508455407 899075427840 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_3_0 _ hr

theorem ok_t5_1_4_0 : checkBoxB6 7828643741919 15284454509952 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 7828643741919 15284454509952 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_4_0 _ hr

theorem ok_t5_1_6_0 : checkBoxB6 2262478041414591 4417210453636224 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2262478041414591 4417210453636224 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_6_0 _ hr

theorem ok_t5_3_1_0 : checkBoxB6 192808038423 378231731712 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 192808038423 378231731712 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_1_0 _ hr

theorem ok_t5_3_2_0 : checkBoxB6 3277736653191 6450952313088 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 3277736653191 6450952313088 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_2_0 _ hr

theorem ok_t5_3_3_0 : checkBoxB6 55721523104247 109687202196480 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 55721523104247 109687202196480 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_3_0 _ hr

theorem ok_t5_3_4_0 : checkBoxB6 947265892772199 1864703450214144 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 947265892772199 1864703450214144 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_4_0 _ hr

theorem ok_t5_4_1_0 : checkBoxB6 2120888422653 4160807403840 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2120888422653 4160807403840 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_1_0 _ hr

theorem ok_t5_4_2_0 : checkBoxB6 36055103185101 70964881832160 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 36055103185101 70964881832160 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_2_0 _ hr

theorem ok_t5_4_3_0 : checkBoxB6 612936754146717 1206634147113600 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 612936754146717 1206634147113600 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_3_0 _ hr

theorem ok_t5_6_1_0 : checkBoxB6 256627499141013 503460796124736 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 256627499141013 503460796124736 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_6_1_0 _ hr

theorem ok_t5_7_1_0 : checkBoxB6 2822902490551143 5538069015727104 53 68 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 68) :
    checkP6 2822902490551143 5538069015727104 53 68 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_7_1_0 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 11154184041 21701978784 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 11154184041 21701978784 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr

theorem ok_t6_1_2_0 : checkBoxB6 189621128697 370139304816 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 189621128697 370139304816 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_2_0 _ hr

theorem ok_t6_1_3_0 : checkBoxB6 3223559187849 6293573847360 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 3223559187849 6293573847360 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_3_0 _ hr

theorem ok_t6_1_4_0 : checkBoxB6 54800506193433 106991961070608 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 54800506193433 106991961070608 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_0 _ hr

theorem ok_t6_3_1_0 : checkBoxB6 1349656268961 2647641411648 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1349656268961 2647641411648 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_0 _ hr

theorem ok_t6_3_2_0 : checkBoxB6 22944156572337 45156995187552 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 22944156572337 45156995187552 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_2_0 _ hr

theorem ok_t6_3_3_0 : checkBoxB6 390050661729729 767816009377920 63 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 390050661729729 767816009377920 63 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_3_0 _ hr

theorem ok_t6_4_1_0 : checkBoxB6 14846218958571 29125864026360 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 14846218958571 29125864026360 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_0 _ hr

theorem ok_t6_4_2_0 : checkBoxB6 252385722295707 496757792005140 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 252385722295707 496757792005140 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_2_0 _ hr

theorem ok_t6_6_1_0 : checkBoxB6 1796392493987091 3524251249168344 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1796392493987091 3524251249168344 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_6_1_0 _ hr

theorem ok_t7_1_1_0 : checkBoxB6 78079288287 151914009600 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 78079288287 151914009600 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_0 _ hr

theorem ok_t7_1_2_0 : checkBoxB6 1327347900879 2590977830400 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1327347900879 2590977830400 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_2_0 _ hr

theorem ok_t7_1_3_0 : checkBoxB6 22564914314943 44055062784000 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 22564914314943 44055062784000 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_3_0 _ hr

theorem ok_t7_1_4_0 : checkBoxB6 383603543354031 748944506995200 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 383603543354031 748944506995200 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_4_0 _ hr

theorem ok_t7_3_1_0 : checkBoxB6 9447593882727 18533509171200 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 9447593882727 18533509171200 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_1_0 _ hr

theorem ok_t7_3_2_0 : checkBoxB6 160609096006359 316099295308800 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 160609096006359 316099295308800 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_2_0 _ hr

theorem ok_t7_3_3_0 : checkBoxB6 2730354632108103 5374717659648000 63 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 2730354632108103 5374717659648000 63 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_3_0 _ hr

theorem ok_t7_4_1_0 : checkBoxB6 103923532709997 203881260384000 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 103923532709997 203881260384000 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_4_1_0 _ hr

theorem ok_t7_4_2_0 : checkBoxB6 1766700056069949 3477308163216000 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1766700056069949 3477308163216000 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_4_2_0 _ hr

theorem ok_t8_1_1_0 : checkBoxB6 546555018009 1063398225312 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 546555018009 1063398225312 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_0 _ hr

theorem ok_t8_1_2_0 : checkBoxB6 9291435306153 18136847509488 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 9291435306153 18136847509488 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_2_0 _ hr

theorem ok_t8_1_3_0 : checkBoxB6 157954400204601 308385485340480 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 157954400204601 308385485340480 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_3_0 _ hr

theorem ok_t8_1_4_0 : checkBoxB6 2685224803478217 5242612328467344 53 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 2685224803478217 5242612328467344 53 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_4_0 _ hr

theorem ok_t8_3_1_0 : checkBoxB6 66133157179089 129734583488064 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 66133157179089 129734583488064 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_1_0 _ hr

theorem ok_t8_3_2_0 : checkBoxB6 1124263672044513 2212695396157536 62 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 62 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1124263672044513 2212695396157536 62 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_2_0 _ hr

theorem ok_t8_4_1_0 : checkBoxB6 727464728969979 1427169034887480 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 727464728969979 1427169034887480 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_4_1_0 _ hr

theorem ok_t10_1_1_0 : checkBoxB6 26781195882441 52106514305184 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 26781195882441 52106514305184 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_1_0 _ hr

theorem ok_t10_1_2_0 : checkBoxB6 455280330001497 888705549538416 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 455280330001497 888705549538416 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_2_0 _ hr

theorem ok_t10_3_1_0 : checkBoxB6 3240524701775361 6356994745232448 53 65 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 65) :
    checkP6 3240524701775361 6356994745232448 53 65 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_3_1_0 _ hr

theorem ok_t12_1_1_0 : checkBoxB6 1312278598239609 2553219202218912 53 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 53 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 1312278598239609 2553219202218912 53 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_1_1_0 _ hr


lemma split_e2 {e2 : ℕ} (hlo : 2 ≤ e2) (hhi : ¬ 13 ≤ e2) (h9 : e2 ≠ 9) (h11 : e2 ≠ 11) :
    e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h9 | exact absurd rfl h11 | decide

lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 10 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := by
  have hlt : e3 < 10 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_ea {ea : ℕ} (hlo : 1 ≤ ea) (hhi : ¬ 9 ≤ ea) (h5 : ea ≠ 5) :
    ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8 := by
  have hlt : ea < 9 := Nat.lt_of_not_le hhi
  interval_cases ea <;> first | exact absurd rfl h5 | decide

lemma check_e2_2 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 4645641 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 1 = 9012384 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 4645641) (s5 := 9012384) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 78975897 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 2 = 153711216 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 78975897) (s5 := 153711216) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 1342590249 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 3 = 2613591360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1342590249) (s5 := 2613591360) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 22824034233 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 4 = 44431553808 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 22824034233) (s5 := 44431553808) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 6 = 6596145893337 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 6 = 12840728062896 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 6596145893337) (s5 := 12840728062896) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_6_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 7 = 112134480186729 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 7 = 218292377569920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 112134480186729) (s5 := 218292377569920) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_7_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 8 = 1906286163174393 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 1 * powSum 17 8 = 3710970419189328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1906286163174393) (s5 := 3710970419189328) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_1_8_p6 hp6 hlo hub)
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 17 ^ 7 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13568272102594209 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 13568272102594209 ≤ 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 13568272102594209 = (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2) * 17 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 562122561 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 17 1 = 1099510848 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 562122561) (s5 := 1099510848) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 9556083537 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 17 2 = 18752768352 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 9556083537) (s5 := 18752768352) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 162453420129 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 17 3 = 318858145920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 162453420129) (s5 := 318858145920) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ 4 = 2761708142193 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 17 4 = 5420649564576 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 2761708142193) (s5 := 5420649564576) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_3_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 2 * 17 ^ 6 = 798133653093777 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 3 * powSum 17 6 = 1566568823673312 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 798133653093777) (s5 := 1566568823673312) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_3_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8779470184031547 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 8779470184031547 ≤ 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 8779470184031547 = (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 6183348171 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 17 1 = 12095370360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 6183348171) (s5 := 12095370360) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 105116918907 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 17 2 = 206293261140 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 105116918907) (s5 := 206293261140) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 17 ^ 3 = 1786987621419 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 17 3 = 3507657404400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1786987621419) (s5 := 3507657404400) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 2 * 17 ^ 4 = 30378789564123 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 4 * powSum 17 4 = 59630847839820 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 30378789564123) (s5 := 59630847839820) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1062315892267817187 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 1062315892267817187 ≤ 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 17 ^ ea := by
          rw [show 1062315892267817187 = (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 17 ^ 1 = 748185128691 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 17 1 = 1463548825944 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 748185128691) (s5 := 1463548825944) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 17 ^ 2 = 12719147187747 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 17 2 = 24961638309156 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 12719147187747) (s5 := 24961638309156) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 17 ^ 3 = 216225502191699 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 17 3 = 424429159523760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 216225502191699) (s5 := 424429159523760) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_6_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 2 * 17 ^ 4 = 3675833537258883 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 6 * powSum 17 4 = 7215377020172028 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 62 := by
        by_contra hgt
        have h6 : 63 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 65 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 67 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3675833537258883 * 63 * 65 * 67 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3675833537258883 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3675833537258883) (s5 := 7215377020172028) (lo6 := 53) (ub6 := 62)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_6_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 40434168909847713 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 40434168909847713 ≤ 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 17 ^ ea := by
          rw [show 40434168909847713 = (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 17 ^ 1 = 8230036415601 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 7 * powSum 17 1 = 16099037836416 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 8230036415601) (s5 := 16099037836416) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_7_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 17 ^ 2 = 139910619065217 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 7 * powSum 17 2 = 274578034209984 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 139910619065217) (s5 := 274578034209984) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_7_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 2 * 17 ^ 3 = 2378480524108689 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 7 * powSum 17 3 = 4668720972560640 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 2378480524108689) (s5 := 4668720972560640) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_7_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16929184906891257 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 16929184906891257 ≤ 3 * 7 ^ 2 * 11 ^ 9 * 13 ^ 2 * 17 ^ ea := by
          rw [show 16929184906891257 = (3 * 7 ^ 2 * 11 ^ 9 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 9 * 13 ^ 2 * 17 ^ 1 = 995834406287721 := by norm_num
      have hs : 732 * powSum 7 2 * powSum 11 9 * powSum 17 1 = 1947983587218720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 995834406287721) (s5 := 1947983587218720) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t2_9_1_p6 hp6 hlo hub)

lemma check_e2_3 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 3 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 9 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6970840844014047 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 6970840844014047 ≤ 3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 6970840844014047 = (3 * 7 ^ 3) * 11 ^ 9 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl | rfl
  · by_cases hea_cut : 8 ≤ ea
    · exfalso
      have ha : 17 ^ 8 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13344003142220751 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 13344003142220751 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 13344003142220751 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2) * 17 ^ 8 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 32519487 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 1 = 63244800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 32519487) (s5 := 63244800) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 552831279 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 2 = 1078675200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 552831279) (s5 := 1078675200) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 9398131743 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 3 = 18340992000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 9398131743) (s5 := 18340992000) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 159768239631 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 4 = 311800377600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 159768239631) (s5 := 311800377600) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 6 = 46173021253359 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 6 = 90110372371200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 46173021253359) (s5 := 90110372371200) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_6_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 2 * 17 ^ 7 = 784941361307103 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 1 * powSum 17 7 = 1531876333824000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 784941361307103) (s5 := 1531876333824000) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_1_7_p6 hp6 hlo hub)
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 17 ^ 7 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 94977904718159463 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 94977904718159463 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 94977904718159463 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2) * 17 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 3934857927 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 17 1 = 7715865600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 3934857927) (s5 := 7715865600) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 66892584759 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 17 2 = 131598374400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 66892584759 - 131598374400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 131598374400 < 2 * 66892584759) hdef6)
        have hval : 131598374400 / (2 * 66892584759 - 131598374400) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 66892584759) (s5 := 131598374400) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 1137173940903 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 17 3 = 2237601024000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1137173940903 - 2237601024000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2237601024000 < 2 * 1137173940903) hdef6)
        have hval : 2237601024000 / (2 * 1137173940903 - 2237601024000) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1137173940903) (s5 := 2237601024000) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ 4 = 19331956995351 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 17 4 = 38039646067200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 19331956995351 - 38039646067200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 38039646067200 < 2 * 19331956995351) hdef6)
        have hval : 38039646067200 / (2 * 19331956995351 - 38039646067200) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 19331956995351) (s5 := 38039646067200) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_3_4_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 2 * 17 ^ 6 = 5586935571656439 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 3 * powSum 17 6 = 10993465429286400 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5586935571656439 - 10993465429286400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 10993465429286400 < 2 * 5586935571656439) hdef6)
        have hval : 10993465429286400 / (2 * 5586935571656439 - 10993465429286400) + 1 = 61 := by norm_num
        omega
      have h6 : 61 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5586935571656439 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5586935571656439 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 61456291288220829 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 61456291288220829 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 61456291288220829 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 43283437197 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 17 1 = 84879792000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 43283437197) (s5 := 84879792000) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 735818432349 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 17 2 = 1447672008000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 735818432349 - 1447672008000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1447672008000 < 2 * 735818432349) hdef6)
        have hval : 1447672008000 / (2 * 735818432349 - 1447672008000) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 735818432349) (s5 := 1447672008000) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 17 ^ 3 = 12508913349933 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 17 3 = 24615139680000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12508913349933 - 24615139680000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 24615139680000 < 2 * 12508913349933) hdef6)
        have hval : 24615139680000 / (2 * 12508913349933 - 24615139680000) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 12508913349933) (s5 := 24615139680000) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 2 * 17 ^ 4 = 212651526948861 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 4 * powSum 17 4 = 418462090104000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 212651526948861 - 418462090104000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 418462090104000 < 2 * 212651526948861) hdef6)
        have hval : 418462090104000 / (2 * 212651526948861 - 418462090104000) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 212651526948861) (s5 := 418462090104000) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 25730834760812181 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 25730834760812181 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 17 ^ ea := by
          rw [show 25730834760812181 = (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 17 ^ 1 = 5237295900837 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 6 * powSum 17 1 = 10270518076800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 5237295900837) (s5 := 10270518076800) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 17 ^ 2 = 89034030314229 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 6 * powSum 17 2 = 175169391643200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 89034030314229 - 175169391643200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 175169391643200 < 2 * 89034030314229) hdef6)
        have hval : 175169391643200 / (2 * 89034030314229 - 175169391643200) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 89034030314229) (s5 := 175169391643200) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_6_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 2 * 17 ^ 3 = 1513578515341893 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 6 * powSum 17 3 = 2978450242272000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1513578515341893 - 2978450242272000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2978450242272000 < 2 * 1513578515341893) hdef6)
        have hval : 2978450242272000 / (2 * 1513578515341893 - 2978450242272000) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1513578515341893) (s5 := 2978450242272000) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_6_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16649363668760823 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 16649363668760823 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 17 ^ ea := by
          rw [show 16649363668760823 = (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 17 ^ 1 = 57610254909207 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 7 * powSum 17 1 = 112975704115200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 57610254909207) (s5 := 112975704115200) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_7_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 2 * 17 ^ 2 = 979374333456519 := by norm_num
      have hs : 732 * powSum 7 3 * powSum 11 7 * powSum 17 2 = 1926863397964800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 979374333456519 - 1926863397964800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1926863397964800 < 2 * 979374333456519) hdef6)
        have hval : 1926863397964800 / (2 * 979374333456519 - 1926863397964800) + 1 = 61 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 979374333456519) (s5 := 1926863397964800) (lo6 := 61) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t3_7_2_p6 hp6 hlo hub)

lemma check_e2_4 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 4 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 9 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 48795885908098329 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 48795885908098329 ≤ 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 48795885908098329 = (3 * 7 ^ 4) * 11 ^ 9 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl | rfl
  · by_cases hea_cut : 8 ≤ ea
    · exfalso
      have ha : 17 ^ 8 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 93408021995545257 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 93408021995545257 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 93408021995545257 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2) * 17 ^ 8 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 227636409 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 1 = 442871712 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 227636409) (s5 := 442871712) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 3869818953 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 2 = 7553423088 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 3869818953) (s5 := 7553423088) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 65786922201 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 3 = 128432796480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 65786922201) (s5 := 128432796480) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 1118377677417 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 4 = 2183382144144 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1118377677417) (s5 := 2183382144144) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 6 = 323211148773513 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 6 = 630997882529328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 323211148773513) (s5 := 630997882529328) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_6_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 2 * 17 ^ 7 = 5494589529149721 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 1 * powSum 17 7 = 10726964027602560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 54 := by
        by_contra hgt
        have h6 : 55 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 57 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 59 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5494589529149721 * 55 * 57 * 59 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5494589529149721 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5494589529149721) (s5 := 10726964027602560) (lo6 := 53) (ub6 := 54)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_1_7_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 39108549001595073 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 39108549001595073 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 39108549001595073 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 27544005489 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 17 1 = 54030348864 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 27544005489) (s5 := 54030348864) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 468248093313 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 17 2 = 921517616736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 468248093313 - 921517616736)
          (deficient_lower_p hp6.pos he6 (by norm_num : 921517616736 < 2 * 468248093313) hdef6)
        have hval : 921517616736 / (2 * 468248093313 - 921517616736) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 468248093313) (s5 := 921517616736) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 7960217586321 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 17 3 = 15668801170560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7960217586321 - 15668801170560)
          (deficient_lower_p hp6.pos he6 (by norm_num : 15668801170560 < 2 * 7960217586321) hdef6)
        have hval : 15668801170560 / (2 * 7960217586321 - 15668801170560) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 7960217586321) (s5 := 15668801170560) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 2 * 17 ^ 4 = 135323698967457 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 3 * powSum 17 4 = 266372621585568 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 135323698967457 - 266372621585568)
          (deficient_lower_p hp6.pos he6 (by norm_num : 266372621585568 < 2 * 135323698967457) hdef6)
        have hval : 266372621585568 / (2 * 135323698967457 - 266372621585568) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 135323698967457) (s5 := 266372621585568) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_3_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 430194039017545803 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 430194039017545803 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 430194039017545803 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 302984060379 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 17 1 = 594370743480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 302984060379) (s5 := 594370743480) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 5150729026443 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 17 2 = 10137323236020 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5150729026443 - 10137323236020)
          (deficient_lower_p hp6.pos he6 (by norm_num : 10137323236020 < 2 * 5150729026443) hdef6)
        have hval : 10137323236020 / (2 * 5150729026443 - 10137323236020) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 5150729026443) (s5 := 10137323236020) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 17 ^ 3 = 87562393449531 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 17 3 = 172367515609200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 87562393449531 - 172367515609200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 172367515609200 < 2 * 87562393449531) hdef6)
        have hval : 172367515609200 / (2 * 87562393449531 - 172367515609200) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 87562393449531) (s5 := 172367515609200) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 2 * 17 ^ 4 = 1488560688642027 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 4 * powSum 17 4 = 2930280785953260 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1488560688642027 - 2930280785953260)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2930280785953260 < 2 * 1488560688642027) hdef6)
        have hval : 2930280785953260 / (2 * 1488560688642027 - 2930280785953260) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1488560688642027) (s5 := 2930280785953260) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 10595049607393251 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 10595049607393251 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 17 ^ ea := by
          rw [show 10595049607393251 = (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 17 ^ 1 = 36661071305859 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 6 * powSum 17 1 = 71919302832792 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 36661071305859) (s5 := 71919302832792) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 2 * 17 ^ 2 = 623238212199603 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 6 * powSum 17 2 = 1226623664981508 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 623238212199603 - 1226623664981508)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1226623664981508 < 2 * 623238212199603) hdef6)
        have hval : 1226623664981508 / (2 * 623238212199603 - 1226623664981508) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 623238212199603) (s5 := 1226623664981508) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_6_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6855620334195633 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 6855620334195633 ≤ 3 * 7 ^ 4 * 11 ^ 7 * 13 ^ 2 * 17 ^ ea := by
          rw [show 6855620334195633 = (3 * 7 ^ 4 * 11 ^ 7 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 7 * 13 ^ 2 * 17 ^ 1 = 403271784364449 := by norm_num
      have hs : 732 * powSum 7 4 * powSum 11 7 * powSum 17 1 = 791112368066688 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 403271784364449) (s5 := 791112368066688) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t4_7_1_p6 hp6 hlo hub)

lemma check_e2_5 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 5 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 9 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 341571201356688303 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 341571201356688303 ≤ 3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 341571201356688303 = (3 * 7 ^ 5) * 11 ^ 9 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl | rfl
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 17 ^ 7 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 38462126704048047 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 38462126704048047 ≤ 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 38462126704048047 = (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2) * 17 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 1593454863 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 17 1 = 3100260096 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1593454863) (s5 := 3100260096) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 27088732671 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 17 2 = 52876658304 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 27088732671) (s5 := 52876658304) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 460508455407 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 17 3 = 899075427840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 460508455407) (s5 := 899075427840) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 7828643741919 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 17 4 = 15284454509952 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 7828643741919) (s5 := 15284454509952) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 2 * 17 ^ 6 = 2262478041414591 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 1 * powSum 17 6 = 4417210453636224 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 2262478041414591) (s5 := 4417210453636224) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_1_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 273759843011165511 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 273759843011165511 ≤ 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 273759843011165511 = (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 192808038423 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 17 1 = 378231731712 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 192808038423) (s5 := 378231731712) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 3277736653191 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 17 2 = 6450952313088 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3277736653191 - 6450952313088)
          (deficient_lower_p hp6.pos he6 (by norm_num : 6450952313088 < 2 * 3277736653191) hdef6)
        have hval : 6450952313088 / (2 * 3277736653191 - 6450952313088) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 3277736653191) (s5 := 6450952313088) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 55721523104247 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 17 3 = 109687202196480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 55721523104247 - 109687202196480)
          (deficient_lower_p hp6.pos he6 (by norm_num : 109687202196480 < 2 * 55721523104247) hdef6)
        have hval : 109687202196480 / (2 * 55721523104247 - 109687202196480) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 55721523104247) (s5 := 109687202196480) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 2 * 17 ^ 4 = 947265892772199 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 3 * powSum 17 4 = 1864703450214144 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 947265892772199 - 1864703450214144)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1864703450214144 < 2 * 947265892772199) hdef6)
        have hval : 1864703450214144 / (2 * 947265892772199 - 1864703450214144) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 947265892772199) (s5 := 1864703450214144) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_3_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 10419924820494189 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 10419924820494189 ≤ 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 10419924820494189 = (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 2120888422653 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 4 * powSum 17 1 = 4160807403840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 2120888422653) (s5 := 4160807403840) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 36055103185101 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 4 * powSum 17 2 = 70964881832160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 36055103185101 - 70964881832160)
          (deficient_lower_p hp6.pos he6 (by norm_num : 70964881832160 < 2 * 36055103185101) hdef6)
        have hval : 70964881832160 / (2 * 36055103185101 - 70964881832160) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 36055103185101) (s5 := 70964881832160) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_4_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 2 * 17 ^ 3 = 612936754146717 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 4 * powSum 17 3 = 1206634147113600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 612936754146717 - 1206634147113600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1206634147113600 < 2 * 612936754146717) hdef6)
        have hval : 1206634147113600 / (2 * 612936754146717 - 1206634147113600) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 612936754146717) (s5 := 1206634147113600) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_4_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 74165347251752757 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 74165347251752757 ≤ 3 * 7 ^ 5 * 11 ^ 6 * 13 ^ 2 * 17 ^ ea := by
          rw [show 74165347251752757 = (3 * 7 ^ 5 * 11 ^ 6 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 6 * 13 ^ 2 * 17 ^ 1 = 256627499141013 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 6 * powSum 17 1 = 503460796124736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 256627499141013) (s5 := 503460796124736) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_6_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 5 * 11 ^ 6 * 13 ^ 2 * 17 ^ 2 = 4362667485397221 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 6 * powSum 17 2 = 8586803578349664 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4362667485397221 - 8586803578349664)
          (deficient_lower_p hp6.pos he6 (by norm_num : 8586803578349664 < 2 * 4362667485397221) hdef6)
        have hval : 8586803578349664 / (2 * 4362667485397221 - 8586803578349664) + 1 = 62 := by norm_num
        omega
      have h6 : 62 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 64 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 66 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4362667485397221 * 62 * 64 * 66 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4362667485397221 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 47989342339369431 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 47989342339369431 ≤ 3 * 7 ^ 5 * 11 ^ 7 * 13 ^ 2 * 17 ^ ea := by
          rw [show 47989342339369431 = (3 * 7 ^ 5 * 11 ^ 7 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 7 * 13 ^ 2 * 17 ^ 1 = 2822902490551143 := by norm_num
      have hs : 732 * powSum 7 5 * powSum 11 7 * powSum 17 1 = 5538069015727104 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 68 := by
        by_contra hgt
        have h6 : 69 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 71 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 73 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2822902490551143 * 69 * 71 * 73 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2822902490551143 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2822902490551143) (s5 := 5538069015727104) (lo6 := 53) (ub6 := 68)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t5_7_1_p6 hp6 hlo hub)

lemma check_e2_6 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 6 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 7 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 7 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 19760317433858001 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 19760317433858001 ≤ 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 19760317433858001 = (3 * 7 ^ 6) * 11 ^ 7 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 15837346289902137 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 15837346289902137 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 15837346289902137 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 11154184041 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 17 1 = 21701978784 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 11154184041) (s5 := 21701978784) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 189621128697 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 17 2 = 370139304816 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 189621128697) (s5 := 370139304816) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 3223559187849 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 17 3 = 6293573847360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 3223559187849) (s5 := 6293573847360) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 54800506193433 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 1 * powSum 17 4 = 106991961070608 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 54800506193433) (s5 := 106991961070608) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6630861249405393 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 6630861249405393 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 6630861249405393 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 1349656268961 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 3 * powSum 17 1 = 2647641411648 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1349656268961) (s5 := 2647641411648) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 22944156572337 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 3 * powSum 17 2 = 45156995187552 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 22944156572337 - 45156995187552)
          (deficient_lower_p hp6.pos he6 (by norm_num : 45156995187552 < 2 * 22944156572337) hdef6)
        have hval : 45156995187552 / (2 * 22944156572337 - 45156995187552) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 22944156572337) (s5 := 45156995187552) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 390050661729729 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 3 * powSum 17 3 = 767816009377920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 390050661729729 - 767816009377920)
          (deficient_lower_p hp6.pos he6 (by norm_num : 767816009377920 < 2 * 390050661729729) hdef6)
        have hval : 767816009377920 / (2 * 390050661729729 - 767816009377920) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 390050661729729) (s5 := 767816009377920) (lo6 := 63) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_3_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 72939473743459323 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 72939473743459323 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 72939473743459323 = (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 14846218958571 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 4 * powSum 17 1 = 29125864026360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 14846218958571) (s5 := 29125864026360) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 252385722295707 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 4 * powSum 17 2 = 496757792005140 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 252385722295707 - 496757792005140)
          (deficient_lower_p hp6.pos he6 (by norm_num : 496757792005140 < 2 * 252385722295707) hdef6)
        have hval : 496757792005140 / (2 * 252385722295707 - 496757792005140) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 252385722295707) (s5 := 496757792005140) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_4_2_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 2 * 17 ^ 3 = 4290557279027019 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 4 * powSum 17 3 = 8446500567644400 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4290557279027019 - 8446500567644400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 8446500567644400 < 2 * 4290557279027019) hdef6)
        have hval : 8446500567644400 / (2 * 4290557279027019 - 8446500567644400) + 1 = 63 := by norm_num
        omega
      have h6 : 63 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4290557279027019 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4290557279027019 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 30538672397780547 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 30538672397780547 ≤ 3 * 7 ^ 6 * 11 ^ 6 * 13 ^ 2 * 17 ^ ea := by
          rw [show 30538672397780547 = (3 * 7 ^ 6 * 11 ^ 6 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 6 * 13 ^ 2 * 17 ^ 1 = 1796392493987091 := by norm_num
      have hs : 732 * powSum 7 6 * powSum 11 6 * powSum 17 1 = 3524251249168344 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1796392493987091) (s5 := 3524251249168344) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t6_6_1_p6 hp6 hlo hub)

lemma check_e2_7 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 7 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 6 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 12574747457909637 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 12574747457909637 ≤ 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 12574747457909637 = (3 * 7 ^ 7) * 11 ^ 6 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 110861424029314959 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 110861424029314959 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 110861424029314959 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 78079288287 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 17 1 = 151914009600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 78079288287) (s5 := 151914009600) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 1327347900879 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 17 2 = 2590977830400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1327347900879) (s5 := 2590977830400) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 22564914314943 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 17 3 = 44055062784000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 22564914314943) (s5 := 44055062784000) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 383603543354031 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 1 * powSum 17 4 = 748944506995200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 383603543354031) (s5 := 748944506995200) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 17 ^ 4 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 46416028745837751 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 46416028745837751 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 46416028745837751 = (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2) * 17 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 9447593882727 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 3 * powSum 17 1 = 18533509171200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 9447593882727) (s5 := 18533509171200) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 160609096006359 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 3 * powSum 17 2 = 316099295308800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 160609096006359 - 316099295308800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 316099295308800 < 2 * 160609096006359) hdef6)
        have hval : 316099295308800 / (2 * 160609096006359 - 316099295308800) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 160609096006359) (s5 := 316099295308800) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_3_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 2 * 17 ^ 3 = 2730354632108103 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 3 * powSum 17 3 = 5374717659648000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 63 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2730354632108103 - 5374717659648000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5374717659648000 < 2 * 2730354632108103) hdef6)
        have hval : 5374717659648000 / (2 * 2730354632108103 - 5374717659648000) + 1 = 63 := by norm_num
        omega
      have hub6 : p6 ≤ 69 := by
        by_contra hgt
        have h6 : 70 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 72 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 74 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2730354632108103 * 70 * 72 * 74 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2730354632108103 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2730354632108103) (s5 := 5374717659648000) (lo6 := 63) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_3_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 30033900953189133 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 30033900953189133 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 30033900953189133 = (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 103923532709997 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 4 * powSum 17 1 = 203881260384000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 103923532709997) (s5 := 203881260384000) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 2 * 17 ^ 2 = 1766700056069949 := by norm_num
      have hs : 732 * powSum 7 7 * powSum 11 4 * powSum 17 2 = 3477308163216000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1766700056069949 - 3477308163216000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3477308163216000 < 2 * 1766700056069949) hdef6)
        have hval : 3477308163216000 / (2 * 1766700056069949 - 3477308163216000) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1766700056069949) (s5 := 3477308163216000) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t7_4_2_p6 hp6 hlo hub)

lemma check_e2_8 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 8 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 6 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 88023232205367459 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 88023232205367459 ≤ 3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 88023232205367459 = (3 * 7 ^ 8) * 11 ^ 6 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 17 ^ 6 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 776029968205204713 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 776029968205204713 ≤ 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 776029968205204713 = (3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2) * 17 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 546555018009 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 1 * powSum 17 1 = 1063398225312 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 546555018009) (s5 := 1063398225312) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 9291435306153 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 1 * powSum 17 2 = 18136847509488 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 9291435306153) (s5 := 18136847509488) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2 * 17 ^ 3 = 157954400204601 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 1 * powSum 17 3 = 308385485340480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 157954400204601) (s5 := 308385485340480) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 2 * 17 ^ 4 = 2685224803478217 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 1 * powSum 17 4 = 5242612328467344 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := by
        by_contra hgt
        have h6 : 70 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 72 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 74 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2685224803478217 * 70 * 72 * 74 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2685224803478217 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2685224803478217) (s5 := 5242612328467344) (lo6 := 53) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19112482424756721 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 19112482424756721 ≤ 3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 19112482424756721 = (3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 66133157179089 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 3 * powSum 17 1 = 129734583488064 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 66133157179089) (s5 := 129734583488064) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 2 * 17 ^ 2 = 1124263672044513 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 3 * powSum 17 2 = 2212695396157536 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 62 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1124263672044513 - 2212695396157536)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2212695396157536 < 2 * 1124263672044513) hdef6)
        have hval : 2212695396157536 / (2 * 1124263672044513 - 2212695396157536) + 1 = 62 := by norm_num
        omega
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1124263672044513) (s5 := 2212695396157536) (lo6 := 62) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_3_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12366900392489643 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 12366900392489643 ≤ 3 * 7 ^ 8 * 11 ^ 4 * 13 ^ 2 * 17 ^ ea := by
          rw [show 12366900392489643 = (3 * 7 ^ 8 * 11 ^ 4 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 8 * 11 ^ 4 * 13 ^ 2 * 17 ^ 1 = 727464728969979 := by norm_num
      have hs : 732 * powSum 7 8 * powSum 11 4 * powSum 17 1 = 1427169034887480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 727464728969979) (s5 := 1427169034887480) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t8_4_1_p6 hp6 hlo hub)

lemma check_e2_10 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 10 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 4 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 4 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 35645771719528971 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 35645771719528971 ≤ 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 35645771719528971 = (3 * 7 ^ 10) * 11 ^ 4 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 17 ^ 3 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7739765610025449 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 7739765610025449 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 7739765610025449 = (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2) * 17 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 2 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 26781195882441 := by norm_num
      have hs : 732 * powSum 7 10 * powSum 11 1 * powSum 17 1 = 52106514305184 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 26781195882441) (s5 := 52106514305184) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t10_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 2 * 17 ^ 2 = 455280330001497 := by norm_num
      have hs : 732 * powSum 7 10 * powSum 11 1 * powSum 17 2 = 888705549538416 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 455280330001497) (s5 := 888705549538416) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t10_1_2_p6 hp6 hlo hub)
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 55088919930181137 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 55088919930181137 ≤ 3 * 7 ^ 10 * 11 ^ 3 * 13 ^ 2 * 17 ^ ea := by
          rw [show 55088919930181137 = (3 * 7 ^ 10 * 11 ^ 3 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 10 * 11 ^ 3 * 13 ^ 2 * 17 ^ 1 = 3240524701775361 := by norm_num
      have hs : 732 * powSum 7 10 * powSum 11 3 * powSum 17 1 = 6356994745232448 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 65 := by
        by_contra hgt
        have h6 : 66 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 68 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 70 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3240524701775361 * 66 * 68 * 70 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3240524701775361 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3240524701775361) (s5 := 6356994745232448) (lo6 := 53) (ub6 := 65)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t10_3_1_p6 hp6 hlo hub)

lemma check_e2_12 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8)
    (hn_eq : n = 3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hnot17_s7 : ¬ 17 ∣ 732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
      (732 * powSum 7 12 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 3 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 3 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 158785710386992689 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      have hm : 158785710386992689 ≤ 3 * 7 ^ 12 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea := by
        rw [show 158785710386992689 = (3 * 7 ^ 12) * 11 ^ 3 * 13 ^ 2 * 17 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl
  · by_cases hea_cut : 2 ≤ ea
    · exfalso
      have ha : 17 ^ 2 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_cut
      have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 22308736170073353 * 53 * 55 * 57 ≤ n := by
        rw [hn_eq]
        have hm : 22308736170073353 ≤ 3 * 7 ^ 12 * 11 ^ 1 * 13 ^ 2 * 17 ^ ea := by
          rw [show 22308736170073353 = (3 * 7 ^ 12 * 11 ^ 1 * 13 ^ 2) * 17 ^ 2 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 12 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 = 1312278598239609 := by norm_num
      have hs : 732 * powSum 7 12 * powSum 11 1 * powSum 17 1 = 2553219202218912 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7; rw [hw] at hn_eq
      have hlo6 : 53 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := hp6_hi
      exact get_checkW7_case (w5 := 1312278598239609) (s5 := 2553219202218912) (lo6 := 53) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
        (fun hlo hub => ok_t12_1_1_p6 hp6 hlo hub)


lemma check_all_tuples {n w7 s7 e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (he2_big : ¬ 13 ≤ e2) (he3_big : ¬ 10 ≤ e3) (hea_big : ¬ 9 ≤ ea)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 732 * powSum 7 e2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 732 * powSum 7 e2 * powSum 11 e3 * powSum 17 ea < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea))
    (hdef6 : 732 * powSum 7 e2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot13_s7 : ¬ 13 ∣ s7)
    (hnot17_s7 : ¬ 17 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he2_ne9 : e2 ≠ 9 := by
    rintro rfl; have hq : 11 ∣ powSum 7 9 := ⟨4279928, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 13 ∣ powSum 7 11 := ⟨177452400, by simp only [powSum]⟩
    exact hnot13_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have hea_ne5 : ea ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 17 5 := ⟨215514, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he2_or : e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 ∨ e2 = 12 := split_e2 he2 he2_big he2_ne9 he2_ne11
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  have hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 ∨ ea = 8 := split_ea hea hea_big hea_ne5
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_e2_2 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_3 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_4 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_5 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_6 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_7 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_8 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_10 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7
  · exact check_e2_12 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot17_s7

/- ## Section 5: `CovBad BAD39039` lifting across `7^(e2-1)`, `11^(e3-1)`, `17^ea`, `p6^e6`, `p7^e7` -/

lemma coprime_39039e_gt13 {q : ℕ} (e2 e3 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w5_gt_pb {q : ℕ} (e2 e3 ea : ℕ) (hq : q.Prime) (hqpa : 17 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea) q :=
  Nat.Coprime.mul_left
    (coprime_39039e_gt13 e2 e3 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq hqpa)

lemma covBad_of_w7 {n e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7) U7 ∧
      79 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w4 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 31202
  have he2_1 : 1 ≤ e2 := by omega
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_39039_e7_e11 e2 e3 he2_1 he3
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (by decide)
  have hU4_ge : 218414 ≤ U4 := by
    have h7p : 7 ^ 1 ≤ 7 ^ (e2 - 1) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have h11p : 1 ≤ 11 ^ (e3 - 1) := pow_pos (by decide : 0 < 11) (e3 - 1)
    have h1 : 7 ^ 1 * 1 * 31202 ≤ U4 :=
      Nat.mul_le_mul_right 31202 (Nat.mul_le_mul h7p h11p)
    have h2 : 218414 = 7 ^ 1 * 1 * 31202 := by norm_num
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
  have hpa_pr : Nat.Prime 17 := by norm_num
  have hcov_a := covBad_lift_new_prime_pow hpa_pr hw4_pos
    (coprime_39039e_gt13 e2 e3 hpa_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 17 + 30 ≤ U4) ea
  set wa := w4 * 17 ^ ea
  set Ua := 17 ^ ea * U4
  have hwa_pos : 0 < wa := Nat.mul_pos hw4_pos (pow_pos (by decide) ea)
  have hap : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 17
  have hUa_ge : 17 * 218414 ≤ Ua := Nat.mul_le_mul hap hU4_ge
  have hrat_a : 79 * wa ≤ 100 * Ua := by
    have h1 := Nat.mul_le_mul_left (17 ^ ea) hrat4
    linarith only [h1, show 17 ^ ea * (79 * w4) = 79 * wa by dsimp [wa]; ring,
      show 17 ^ ea * (100 * U4) = 100 * Ua by dsimp [Ua]; ring]
  set w5 := wa
  set U5 := Ua
  have hcov5 : CovBad BAD39039 w5 U5 := hcov_a
  have hw5_pos : 0 < w5 := hwa_pos
  have hrat5 : 79 * w5 ≤ 100 * U5 := hrat_a
  have hw5_ge : 4645641 ≤ w5 := by
    have h2p : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h1 : 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ≤ w5 := by
      dsimp only [w5, wa, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p)) hap
    have h2 : 4645641 = 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 3713038 ≤ U5 := by
    have h2 : 3713038 = 17 * 218414 := by norm_num
    rw [h2]; exact hUa_ge
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e2 e3 ea hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 60000 := by
    by_contra hge
    have hge' : 60000 ≤ p6 := not_lt.mp hge
    have h1 : 60000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 60000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 60000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 4645641 * 60000 * 60000 * 60000 ≤ n := by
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
  have hw6_ge : 246218973 ≤ w6 := by
    have h1 : 4645641 * 53 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 246218973 = 4645641 * 53 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 2020000 := by
    by_contra hge
    have hge' : 2020000 ≤ p7 := not_lt.mp hge
    have h1 : 2020000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 2020000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 246218973 * 2020000 * 2020000 ≤ n := by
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

/- ## Section 6: Main assembly for `39039_7sq_17_conn` -/

lemma main_factored {n e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 53 ≤ p6) (hp6_hi : p6 ≤ 71) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he2_big : 13 ≤ e2
  · exfalso
    have h2 : 7 ^ 13 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 13 * 11 * 13 ^ 2 * 17 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he3_big : 10 ≤ e3
  · exfalso
    have h2 : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3 : 11 ^ 10 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have ha : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 17
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 2 * 11 ^ 10 * 13 ^ 2 * 17 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases hea_big : 9 ≤ ea
  · exfalso
    have h2 : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 17 ^ 9 ≤ 17 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 17) hea_big
    have h6 : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 57 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ^ 9 * 53 * 55 * 57 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

  set w5 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2 * 17 ^ ea
  set s5 := 732 * powSum 7 e2 * powSum 11 e3 * powSum 17 ea
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (by decide)) (pow_pos (by decide) ea)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e2 e3 ea hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_pb e2 e3 ea hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hpa_pr : Nat.Prime 17 := by norm_num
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
    have hc4 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 2) (17 ^ ea) :=
      (coprime_39039e_gt13 e2 e3 hpa_pr (by norm_num)).pow_right ea
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    have h13 : sigma 1 (13 ^ 2) = 183 := by have := (powSum_eq_sigma (by decide : Nat.Prime 13) 2).symm; simpa [powSum] using this
    rw [h3, h13, ← powSum_eq_sigma (by decide : Nat.Prime 7), ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma hpa_pr]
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
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _) _
  have h7_w7 : 7 ∣ w7 := by
    have hd : 7 ∣ 7 ^ e2 := dvd_pow_self 7 (by omega)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h13_w7 : 13 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (⟨13, by norm_num⟩ : 13 ∣ 13 ^ 2) _) _) _) _
  have h17_w7 : 17 ∣ w7 := by
    have hd : 17 ∣ 17 ^ ea := dvd_pow_self 17 (Nat.ne_of_gt hea)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have h3_odd : Odd 3 := ⟨1, by norm_num⟩
    have h7_odd : Odd 7 := ⟨3, by norm_num⟩
    have h11_odd : Odd 11 := ⟨5, by norm_num⟩
    have h13_odd : Odd (13 ^ 2) := ⟨84, by norm_num⟩
    have hpa_odd : Odd 17 := ⟨8, by norm_num⟩
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact ((((((h3_odd.mul h7_odd.pow).mul h11_odd.pow).mul h13_odd).mul hpa_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow)
  have h12_s7 : 12 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (⟨61, by norm_num⟩ : 12 ∣ 732) _) _) _) _) _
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
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea he2_big he3_big hea_big
      hp6_lo hp6_hi hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h7_w7 (by norm_num))
      (hnot_dvd h11_w7 (by norm_num))
      (hnot_dvd h13_w7 (by norm_num))
      (hnot_dvd h17_w7 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he2 he3 hea hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 13542043515 ≤ w7 := by
    have h2p : 7 ^ 2 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have hap : 17 ≤ 17 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 17
    have h6p : 53 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 55 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 * 53 * 55 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p)) hap) h6p) h7p
    have h2 : 13542043515 = 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 * 53 * 55 := by norm_num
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
    have hnot17_sn := hnot_sn h17_w7 (by norm_num) (by norm_num)
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea he2_big he3_big hea_big
      hp6_lo hp6_hi hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot17_sn (dvd_mul_of_dvd_left h _))
    have hs7_30 : 30 < s7 := by
      have hpos : 1 ≤ powSum 7 e2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 7 e2) (powSum_pos 11 e3))
          (powSum_pos 17 ea)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 732 * (powSum 7 e2 * powSum 11 e3 * powSum 17 ea * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    have hkill8 : hasKill39039 (powSum p8 e8) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot13_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot17_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_30 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h_cov xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, _, hx4e⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  dsimp only at hx2_le hx3_le hx5_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  have he4 : x4.2 = 2 := (hx4e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, hp6_2, hp6, hp6_odd, he6, hp67, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, htriv⟩
    by_cases hcut : 73 ≤ p6
    · exact h_cov [x1, x2, x3, x4, x5] [(p6, e6), (p7, e7), (p8, e8)]
        ⟨hxs, ⟨hcut, hp6_2, hp6, hp6_odd, he6, hp67, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, htriv⟩, hys_len⟩
        hpc hsize hweird hprim
    have hp6_hi : p6 ≤ 71 := by rcases hp6_odd with ⟨k, hk⟩; omega
    have hn_eq : n = 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 2 * 17 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
        he1, he4]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx2_le hx3_le hx5_le hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdConn39039_7sq_17

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.OddWeirdConn39039_7sq_17.main
