import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4`

Proves `closes [(3, 1, true), (7, 1, true), (11, 1, false), (13, 2, true), (19, 1, false), (31, 1, false)] 61 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `39039 = 3 * 7 * 11 * 13^2`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`,
   `step = 2`, `U = 31202`, `79 * 39039 ≤ 100 * 31202`), lifted across `11^(e3 - 1)` via
   `ModCover(39039, 11) = [1, 3, 7, 13]` (sum 24), and unconditionally across `19^ea`, `31^eb`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {6, 30}` checker:** Across the 33 surviving `(e3, ea, eb)` triples
   (with `7, 11, 13, 19, 31 ∤ s`), proving `4 * p8 < w7` (`3 * p8 + 30 ≤ U7`) and eliminating `E ∈ {6, 30}`.
-/

namespace OMA.OddWeirdBox39039_19_31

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

lemma ok_mod_39039_11 : checkModCover 39039 11 24 [1, 3, 7, 13] = true := by decide +kernel

lemma covBad_lift_39039_e11 (e3 : ℕ) (he3 : 1 ≤ e3) :
    CovBad BAD39039 (3 * 7 * 11 ^ e3 * 13 ^ 2) (11 ^ (e3 - 1) * 31202) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 11) (by decide : 0 < 39039)
    covBad_base_39039 bad_le_39039 ok_mod_39039_11 (by decide : 11 * (30 + 1) + 24 ≤ 31202 + 1) (e3 - 1)
  have hm : 39039 * 11 ^ (e3 - 1) = 3 * 7 * 11 ^ e3 * 13 ^ 2 := by
    have hp11 : 11 ^ 1 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    calc 39039 * 11 ^ (e3 - 1) = 3 * 7 * (11 ^ 1 * 11 ^ (e3 - 1)) * 13 ^ 2 := by ring
      _ = 3 * 7 * 11 ^ e3 * 13 ^ 2 := by rw [hp11]
  rwa [hm] at h1

def hasSmallFactor43 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0

def hasKill39039 (s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 13) 0 ||
  Nat.beq (s % 19) 0 || Nat.beq (s % 31) 0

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
    checkB7Loop w6 s6 lo7 ub7 70 b7_0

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
  else checkP6Pow w5 s5 p6 7 p6 (p6 + 1)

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
    (h19 : s % 19 ≠ 0) (h31 : s % 31 ≠ 0) :
    hasKill39039 s = false := by
  simp only [hasKill39039, beq_false h7, beq_false h11, beq_false h13,
    beq_false h19, beq_false h31, Bool.false_or]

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
  have hp7_chk := checkB7Loop_sound 70 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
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
  have hstart : checkP6Pow w5 s5 p6 7 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 7 hp6.pos hstart e6 he6 hlim6e hdef6 hkill6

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
    (hnot19 : ¬ 19 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot31 : ¬ 31 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot31 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot31 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `39039_19_31` -/

theorem ok_t1_1_1_0 : checkBoxB6 22993971 44974080 61 134 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 134) :
    checkP6 22993971 44974080 61 134 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_0 _ hr

theorem ok_t1_1_2_0 : checkBoxB6 712813101 1395601920 61 140 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 140) :
    checkP6 712813101 1395601920 61 140 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_2_0 _ hr

theorem ok_t1_1_6_0 : checkBoxB6 658297867848621 1288910945825280 61 112 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 112) :
    checkP6 658297867848621 1288910945825280 61 112 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_0 _ hr

theorem ok_t1_2_1_0 : checkBoxB6 436885449 856756224 61 152 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 152) :
    checkP6 436885449 856756224 61 152 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_1_0 _ hr

theorem ok_t1_2_2_0 : checkBoxB6 13543448919 26586216576 61 160 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 160) :
    checkP6 13543448919 26586216576 61 160 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_2_0 _ hr

theorem ok_t1_3_1_0 : checkBoxB6 8300823531 16280616960 61 153 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 153) :
    checkP6 8300823531 16280616960 61 153 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_1_0 _ hr

theorem ok_t1_3_2_0 : checkBoxB6 257325529461 505207895040 61 161 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 161) :
    checkP6 257325529461 505207895040 61 161 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_2_0 _ hr

theorem ok_t1_4_1_0 : checkBoxB6 157715647089 309333970944 61 153 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 153) :
    checkP6 157715647089 309333970944 61 153 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_0 _ hr

theorem ok_t1_4_2_0 : checkBoxB6 4889185059759 9599019785856 61 161 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 161) :
    checkP6 4889185059759 9599019785856 61 161 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_0 _ hr

theorem ok_t1_6_1_0 : checkBoxB6 56935348599129 111669608484864 61 153 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 153) :
    checkP6 56935348599129 111669608484864 61 153 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_0 _ hr

theorem ok_t1_6_2_0 : checkBoxB6 1764995806572999 3465247538295936 61 80 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 80) :
    checkP6 1764995806572999 3465247538295936 61 80 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_2_0 _ hr

theorem ok_t1_7_1_0 : checkBoxB6 1081771623383451 2121722563461120 61 95 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 95) :
    checkP6 1081771623383451 2121722563461120 61 95 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_1_0 _ hr

theorem ok_t3_1_1_0 : checkBoxB6 2782270491 5486837760 71 212 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_1_1_210 : checkBoxB6 2782270491 5486837760 71 212 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 71 ≤ p6) (hub : p6 ≤ 212) :
    checkP6 2782270491 5486837760 71 212 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_210 _ hr

theorem ok_t3_1_2_0 : checkBoxB6 86250385221 170263434240 77 229 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_1_2_210 : checkBoxB6 86250385221 170263434240 77 229 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 77 ≤ p6) (hub : p6 ≤ 229) :
    checkP6 86250385221 170263434240 77 229 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_210 _ hr

theorem ok_t3_2_1_0 : checkBoxB6 52863139329 104524259328 87 261 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_1_210 : checkBoxB6 52863139329 104524259328 87 261 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 87 ≤ p6) (hub : p6 ≤ 261) :
    checkP6 52863139329 104524259328 87 261 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_210 _ hr

theorem ok_t3_2_2_0 : checkBoxB6 1638757319199 3243518422272 96 287 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_210 : checkBoxB6 1638757319199 3243518422272 96 287 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 96 ≤ p6) (hub : p6 ≤ 287) :
    checkP6 1638757319199 3243518422272 96 287 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_210 _ hr

theorem ok_t3_3_1_0 : checkBoxB6 1004399647251 1986235269120 89 265 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_3_1_210 : checkBoxB6 1004399647251 1986235269120 89 265 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 89 ≤ p6) (hub : p6 ≤ 265) :
    checkP6 1004399647251 1986235269120 89 265 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_210 _ hr

theorem ok_t3_3_2_0 : checkBoxB6 31136389064781 61635363194880 97 291 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_3_2_210 : checkBoxB6 31136389064781 61635363194880 97 291 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 97 ≤ p6) (hub : p6 ≤ 291) :
    checkP6 31136389064781 61635363194880 97 291 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_2_210 _ hr

theorem ok_t3_4_1_0 : checkBoxB6 19083593297769 37738744455168 89 265 0 MOD210_COP = true := by decide +kernel
theorem ok_t3_4_1_210 : checkBoxB6 19083593297769 37738744455168 89 265 210 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 89 ≤ p6) (hub : p6 ≤ 265) :
    checkP6 19083593297769 37738744455168 89 265 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_210 _ hr

theorem ok_t3_4_2_0 : checkBoxB6 591591392230839 1171080413874432 97 117 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 97 ≤ p6) (hub : p6 ≤ 117) :
    checkP6 591591392230839 1171080413874432 97 117 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_2_0 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 30604975401 60358963200 71 213 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_210 : checkBoxB6 30604975401 60358963200 71 213 210 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 71 ≤ p6) (hub : p6 ≤ 213) :
    checkP6 30604975401 60358963200 71 213 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_210 _ hr

theorem ok_t4_1_2_0 : checkBoxB6 948754237431 1873014076800 77 230 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_210 : checkBoxB6 948754237431 1873014076800 77 230 210 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 77 ≤ p6) (hub : p6 ≤ 230) :
    checkP6 948754237431 1873014076800 77 230 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_210 _ hr

theorem ok_t4_2_1_0 : checkBoxB6 581494532619 1149838248960 88 263 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_2_1_210 : checkBoxB6 581494532619 1149838248960 88 263 210 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 88 ≤ p6) (hub : p6 ≤ 263) :
    checkP6 581494532619 1149838248960 88 263 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_210 _ hr

theorem ok_t4_2_2_0 : checkBoxB6 18026330511189 35680918163040 96 288 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_2_2_210 : checkBoxB6 18026330511189 35680918163040 96 288 210 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 96 ≤ p6) (hub : p6 ≤ 288) :
    checkP6 18026330511189 35680918163040 96 288 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_2_210 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 11048396119761 21849944678400 89 266 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_210 : checkBoxB6 11048396119761 21849944678400 89 266 210 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 89 ≤ p6) (hub : p6 ≤ 266) :
    checkP6 11048396119761 21849944678400 89 266 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_210 _ hr

theorem ok_t4_3_2_0 : checkBoxB6 342500279712591 678031095801600 98 140 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 98 ≤ p6) (hub : p6 ≤ 140) :
    checkP6 342500279712591 678031095801600 98 140 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_2_0 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 209919526275459 415151966837760 89 166 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 89 ≤ p6) (hub : p6 ≤ 166) :
    checkP6 209919526275459 415151966837760 89 166 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 3703202023521 7303479521280 71 213 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_210 : checkBoxB6 3703202023521 7303479521280 71 213 210 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 71 ≤ p6) (hub : p6 ≤ 213) :
    checkP6 3703202023521 7303479521280 71 213 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_210 _ hr

theorem ok_t6_1_2_0 : checkBoxB6 114799262729151 226636098894720 77 203 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 77 ≤ p6) (hub : p6 ≤ 203) :
    checkP6 114799262729151 226636098894720 77 203 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_2_0 _ hr

theorem ok_t6_2_1_0 : checkBoxB6 70360838446899 139131284880384 88 240 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_2_1_210 : checkBoxB6 70360838446899 139131284880384 88 240 210 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 88 ≤ p6) (hub : p6 ≤ 240) :
    checkP6 70360838446899 139131284880384 88 240 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_210 _ hr

theorem ok_t7_1_1_0 : checkBoxB6 40735222258731 80338278481920 71 213 0 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_210 : checkBoxB6 40735222258731 80338278481920 71 213 210 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 71 ≤ p6) (hub : p6 ≤ 213) :
    checkP6 40735222258731 80338278481920 71 213 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_210 _ hr

theorem ok_t7_1_2_0 : checkBoxB6 1262791890020661 2492997204142080 77 90 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 77 ≤ p6) (hub : p6 ≤ 90) :
    checkP6 1262791890020661 2492997204142080 77 90 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_2_0 _ hr

theorem ok_t7_2_1_0 : checkBoxB6 773969222915889 1530444205080576 88 106 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 88 ≤ p6) (hub : p6 ≤ 106) :
    checkP6 773969222915889 1530444205080576 88 106 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_2_1_0 _ hr


lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 9 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by
  have hlt : e3 < 9 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_ea {ea : ℕ} (hlo : 1 ≤ ea) (hhi : ¬ 8 ≤ ea) (h5 : ea ≠ 5) :
    ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := by
  have hlt : ea < 8 := Nat.lt_of_not_le hhi
  interval_cases ea <;> first | exact absurd rfl h5 | decide

lemma split_eb {eb : ℕ} (hlo : 1 ≤ eb) (hhi : ¬ 7 ≤ eb) (h3 : eb ≠ 3) (h4 : eb ≠ 4) (h5 : eb ≠ 5) :
    eb = 1 ∨ eb = 2 ∨ eb = 6 := by
  have hlt : eb < 7 := Nat.lt_of_not_le hhi
  interval_cases eb <;> first | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | decide

lemma check_e3_1 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7) (heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6)
    (hn_eq : n = 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
      (5856 * powSum 11 1 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 31 ^ 1 = 22993971 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 1 * powSum 31 1 = 44974080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 134 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 44974080 < 2 * 22993971) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 22993971) (s5 := 44974080) (lo6 := 61) (ub6 := 134)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 31 ^ 2 = 712813101 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 1 * powSum 31 2 = 1395601920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 140 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1395601920 < 2 * 712813101) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 712813101) (s5 := 1395601920) (lo6 := 61) (ub6 := 140)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_1_2_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 31 ^ 6 = 658297867848621 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 1 * powSum 31 6 = 1288910945825280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 112 := by
        by_contra hgt
        have h6 : 113 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 115 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 117 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 658297867848621 * 113 * 115 * 117 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 658297867848621 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 658297867848621) (s5 := 1288910945825280) (lo6 := 61) (ub6 := 112)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_1_6_p6 hp6 hlo hub)
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 31 ^ 1 = 436885449 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 2 * powSum 31 1 = 856756224 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 152 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 856756224 < 2 * 436885449) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 436885449) (s5 := 856756224) (lo6 := 61) (ub6 := 152)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 31 ^ 2 = 13543448919 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 2 * powSum 31 2 = 26586216576 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 160 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 26586216576 < 2 * 13543448919) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 13543448919) (s5 := 26586216576) (lo6 := 61) (ub6 := 160)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_2_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12507659489123799 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 31 ^ 6 = 12507659489123799 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 31 ^ 1 = 8300823531 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 3 * powSum 31 1 = 16280616960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 153 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 16280616960 < 2 * 8300823531) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 8300823531) (s5 := 16280616960) (lo6 := 61) (ub6 := 153)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 31 ^ 2 = 257325529461 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 3 * powSum 31 2 = 505207895040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 161 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 505207895040 < 2 * 257325529461) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 257325529461) (s5 := 505207895040) (lo6 := 61) (ub6 := 161)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_3_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 237645530293352181 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 31 ^ 6 = 237645530293352181 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 31 ^ 1 = 157715647089 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 4 * powSum 31 1 = 309333970944 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 153 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 309333970944 < 2 * 157715647089) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 157715647089) (s5 := 309333970944) (lo6 := 61) (ub6 := 153)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 31 ^ 2 = 4889185059759 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 4 * powSum 31 2 = 9599019785856 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 161 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 9599019785856 < 2 * 4889185059759) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 4889185059759) (s5 := 9599019785856) (lo6 := 61) (ub6 := 161)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_4_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4515265075573691439 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 31 ^ 6 = 4515265075573691439 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 31 ^ 1 = 56935348599129 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 6 * powSum 31 1 = 111669608484864 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 153 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 111669608484864 < 2 * 56935348599129) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 56935348599129) (s5 := 111669608484864) (lo6 := 61) (ub6 := 153)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 31 ^ 2 = 1764995806572999 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 6 * powSum 31 2 = 3465247538295936 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 80 := by
        by_contra hgt
        have h6 : 81 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 83 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 85 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1764995806572999 * 81 * 83 * 85 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1764995806572999 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1764995806572999) (s5 := 3465247538295936) (lo6 := 61) (ub6 := 80)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_6_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1630010692282102609479 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 31 ^ 6 = 1630010692282102609479 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 31 ^ 1 = 1081771623383451 := by norm_num
      have hs : 5856 * powSum 11 1 * powSum 19 7 * powSum 31 1 = 2121722563461120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 61 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 95 := by
        by_contra hgt
        have h6 : 96 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 98 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 100 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1081771623383451 * 96 * 98 * 100 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1081771623383451 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1081771623383451) (s5 := 2121722563461120) (lo6 := 61) (ub6 := 95)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t1_7_1_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 33534920324886981 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 31 ^ 2 = 33534920324886981 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 30970203153359949580101 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 31 ^ 6 = 30970203153359949580101 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_3 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7) (heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6)
    (hn_eq : n = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
      (5856 * powSum 11 3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 31 ^ 1 = 2782270491 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 1 * powSum 31 1 = 5486837760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 71 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2782270491 - 5486837760)
          (deficient_lower_p hp6.pos he6 (by norm_num : 5486837760 < 2 * 2782270491) hdef6)
        have hval : 5486837760 / (2 * 2782270491 - 5486837760) + 1 = 71 := by norm_num
        omega
      have hub6 : p6 ≤ 212 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 5486837760 < 2 * 2782270491) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2782270491) (s5 := 5486837760) (lo6 := 71) (ub6 := 212)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 31 ^ 2 = 86250385221 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 1 * powSum 31 2 = 170263434240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 77 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 86250385221 - 170263434240)
          (deficient_lower_p hp6.pos he6 (by norm_num : 170263434240 < 2 * 86250385221) hdef6)
        have hval : 170263434240 / (2 * 86250385221 - 170263434240) + 1 = 77 := by norm_num
        omega
      have hub6 : p6 ≤ 229 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 170263434240 < 2 * 86250385221) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 86250385221) (s5 := 170263434240) (lo6 := 77) (ub6 := 229)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_1_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 79654042009683141 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 31 ^ 6 = 79654042009683141 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 31 ^ 1 = 52863139329 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 2 * powSum 31 1 = 104524259328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 87 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 52863139329 - 104524259328)
          (deficient_lower_p hp6.pos he6 (by norm_num : 104524259328 < 2 * 52863139329) hdef6)
        have hval : 104524259328 / (2 * 52863139329 - 104524259328) + 1 = 87 := by norm_num
        omega
      have hub6 : p6 ≤ 261 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 104524259328 < 2 * 52863139329) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 52863139329) (s5 := 104524259328) (lo6 := 87) (ub6 := 261)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 31 ^ 2 = 1638757319199 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 2 * powSum 31 2 = 3243518422272 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 96 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1638757319199 - 3243518422272)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3243518422272 < 2 * 1638757319199) hdef6)
        have hval : 3243518422272 / (2 * 1638757319199 - 3243518422272) + 1 = 96 := by norm_num
        omega
      have hub6 : p6 ≤ 287 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 3243518422272 < 2 * 1638757319199) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1638757319199) (s5 := 3243518422272) (lo6 := 96) (ub6 := 287)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_2_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1513426798183979679 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 31 ^ 6 = 1513426798183979679 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 31 ^ 1 = 1004399647251 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 3 * powSum 31 1 = 1986235269120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 89 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1004399647251 - 1986235269120)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1986235269120 < 2 * 1004399647251) hdef6)
        have hval : 1986235269120 / (2 * 1004399647251 - 1986235269120) + 1 = 89 := by norm_num
        omega
      have hub6 : p6 ≤ 265 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1986235269120 < 2 * 1004399647251) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1004399647251) (s5 := 1986235269120) (lo6 := 89) (ub6 := 265)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 31 ^ 2 = 31136389064781 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 3 * powSum 31 2 = 61635363194880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 97 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 31136389064781 - 61635363194880)
          (deficient_lower_p hp6.pos he6 (by norm_num : 61635363194880 < 2 * 31136389064781) hdef6)
        have hval : 61635363194880 / (2 * 31136389064781 - 61635363194880) + 1 = 97 := by norm_num
        omega
      have hub6 : p6 ≤ 291 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 61635363194880 < 2 * 31136389064781) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 31136389064781) (s5 := 61635363194880) (lo6 := 97) (ub6 := 291)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_3_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 28755109165495613901 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 31 ^ 6 = 28755109165495613901 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 31 ^ 1 = 19083593297769 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 4 * powSum 31 1 = 37738744455168 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 89 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 19083593297769 - 37738744455168)
          (deficient_lower_p hp6.pos he6 (by norm_num : 37738744455168 < 2 * 19083593297769) hdef6)
        have hval : 37738744455168 / (2 * 19083593297769 - 37738744455168) + 1 = 89 := by norm_num
        omega
      have hub6 : p6 ≤ 265 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 37738744455168 < 2 * 19083593297769) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 19083593297769) (s5 := 37738744455168) (lo6 := 89) (ub6 := 265)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 31 ^ 2 = 591591392230839 := by norm_num
      have hs : 5856 * powSum 11 3 * powSum 19 4 * powSum 31 2 = 1171080413874432 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 97 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 591591392230839 - 1171080413874432)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1171080413874432 < 2 * 591591392230839) hdef6)
        have hval : 1171080413874432 / (2 * 591591392230839 - 1171080413874432) + 1 = 97 := by norm_num
        omega
      have hub6 : p6 ≤ 117 := by
        by_contra hgt
        have h6 : 118 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 120 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 122 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 591591392230839 * 118 * 120 * 122 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 591591392230839 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 591591392230839) (s5 := 1171080413874432) (lo6 := 97) (ub6 := 117)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t3_4_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 546347074144416664119 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 31 ^ 6 = 546347074144416664119 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6889177180494609 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 6889177180494609 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 31 ^ eb := by
        rw [show 6889177180494609 = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 130894366429397571 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 130894366429397571 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 7 * 31 ^ eb := by
        rw [show 130894366429397571 = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 7 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_4 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7) (heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6)
    (hn_eq : n = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
      (5856 * powSum 11 4 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 31 ^ 1 = 30604975401 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 1 * powSum 31 1 = 60358963200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 71 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 30604975401 - 60358963200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 60358963200 < 2 * 30604975401) hdef6)
        have hval : 60358963200 / (2 * 30604975401 - 60358963200) + 1 = 71 := by norm_num
        omega
      have hub6 : p6 ≤ 213 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 60358963200 < 2 * 30604975401) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 30604975401) (s5 := 60358963200) (lo6 := 71) (ub6 := 213)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 31 ^ 2 = 948754237431 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 1 * powSum 31 2 = 1873014076800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 77 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 948754237431 - 1873014076800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1873014076800 < 2 * 948754237431) hdef6)
        have hval : 1873014076800 / (2 * 948754237431 - 1873014076800) + 1 = 77 := by norm_num
        omega
      have hub6 : p6 ≤ 230 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1873014076800 < 2 * 948754237431) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 948754237431) (s5 := 1873014076800) (lo6 := 77) (ub6 := 230)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_1_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 876194462106514551 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 31 ^ 6 = 876194462106514551 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 31 ^ 1 = 581494532619 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 2 * powSum 31 1 = 1149838248960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 88 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 581494532619 - 1149838248960)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1149838248960 < 2 * 581494532619) hdef6)
        have hval : 1149838248960 / (2 * 581494532619 - 1149838248960) + 1 = 88 := by norm_num
        omega
      have hub6 : p6 ≤ 263 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1149838248960 < 2 * 581494532619) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 581494532619) (s5 := 1149838248960) (lo6 := 88) (ub6 := 263)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_2_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 31 ^ 2 = 18026330511189 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 2 * powSum 31 2 = 35680918163040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 96 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 18026330511189 - 35680918163040)
          (deficient_lower_p hp6.pos he6 (by norm_num : 35680918163040 < 2 * 18026330511189) hdef6)
        have hval : 35680918163040 / (2 * 18026330511189 - 35680918163040) + 1 = 96 := by norm_num
        omega
      have hub6 : p6 ≤ 288 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 35680918163040 < 2 * 18026330511189) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 18026330511189) (s5 := 35680918163040) (lo6 := 96) (ub6 := 288)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_2_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16647694780023776469 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 31 ^ 6 = 16647694780023776469 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 31 ^ 1 = 11048396119761 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 3 * powSum 31 1 = 21849944678400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 89 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 11048396119761 - 21849944678400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 21849944678400 < 2 * 11048396119761) hdef6)
        have hval : 21849944678400 / (2 * 11048396119761 - 21849944678400) + 1 = 89 := by norm_num
        omega
      have hub6 : p6 ≤ 266 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 21849944678400 < 2 * 11048396119761) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 11048396119761) (s5 := 21849944678400) (lo6 := 89) (ub6 := 266)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 31 ^ 2 = 342500279712591 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 3 * powSum 31 2 = 678031095801600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 98 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 342500279712591 - 678031095801600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 678031095801600 < 2 * 342500279712591) hdef6)
        have hval : 678031095801600 / (2 * 342500279712591 - 678031095801600) + 1 = 98 := by norm_num
        omega
      have hub6 : p6 ≤ 140 := by
        by_contra hgt
        have h6 : 141 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 143 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 145 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 342500279712591 * 141 * 143 * 145 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 342500279712591 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 342500279712591) (s5 := 678031095801600) (lo6 := 98) (ub6 := 140)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_3_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 316306200820451752911 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 31 ^ 6 = 316306200820451752911 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 31 ^ 1 = 209919526275459 := by norm_num
      have hs : 5856 * powSum 11 4 * powSum 19 4 * powSum 31 1 = 415151966837760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 89 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 209919526275459 - 415151966837760)
          (deficient_lower_p hp6.pos he6 (by norm_num : 415151966837760 < 2 * 209919526275459) hdef6)
        have hval : 415151966837760 / (2 * 209919526275459 - 415151966837760) + 1 = 89 := by norm_num
        omega
      have hub6 : p6 ≤ 166 := by
        by_contra hgt
        have h6 : 167 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 169 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 171 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 209919526275459 * 167 * 169 * 171 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 209919526275459 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 209919526275459) (s5 := 415151966837760) (lo6 := 89) (ub6 := 166)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t4_4_1_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6507505314539229 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 31 ^ 2 = 6507505314539229 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6009817815588583305309 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 31 ^ 6 = 6009817815588583305309 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 75780948985440699 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 75780948985440699 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 6 * 31 ^ eb := by
        rw [show 75780948985440699 = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1439838030723373281 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 1439838030723373281 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 7 * 31 ^ eb := by
        rw [show 1439838030723373281 = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 7 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_6 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7) (heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6)
    (hn_eq : n = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
      (5856 * powSum 11 6 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 31 ^ 1 = 3703202023521 := by norm_num
      have hs : 5856 * powSum 11 6 * powSum 19 1 * powSum 31 1 = 7303479521280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 71 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3703202023521 - 7303479521280)
          (deficient_lower_p hp6.pos he6 (by norm_num : 7303479521280 < 2 * 3703202023521) hdef6)
        have hval : 7303479521280 / (2 * 3703202023521 - 7303479521280) + 1 = 71 := by norm_num
        omega
      have hub6 : p6 ≤ 213 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 7303479521280 < 2 * 3703202023521) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3703202023521) (s5 := 7303479521280) (lo6 := 71) (ub6 := 213)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t6_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 31 ^ 2 = 114799262729151 := by norm_num
      have hs : 5856 * powSum 11 6 * powSum 19 1 * powSum 31 2 = 226636098894720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 77 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 114799262729151 - 226636098894720)
          (deficient_lower_p hp6.pos he6 (by norm_num : 226636098894720 < 2 * 114799262729151) hdef6)
        have hval : 226636098894720 / (2 * 114799262729151 - 226636098894720) + 1 = 77 := by norm_num
        omega
      have hub6 : p6 ≤ 203 := by
        by_contra hgt
        have h6 : 204 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 206 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 208 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 114799262729151 * 204 * 206 * 208 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 114799262729151 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 114799262729151) (s5 := 226636098894720) (lo6 := 77) (ub6 := 203)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t6_1_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 106019529914888260671 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 31 ^ 6 = 106019529914888260671 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 31 ^ 1 = 70360838446899 := by norm_num
      have hs : 5856 * powSum 11 6 * powSum 19 2 * powSum 31 1 = 139131284880384 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 88 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 70360838446899 - 139131284880384)
          (deficient_lower_p hp6.pos he6 (by norm_num : 139131284880384 < 2 * 70360838446899) hdef6)
        have hval : 139131284880384 / (2 * 70360838446899 - 139131284880384) + 1 = 88 := by norm_num
        omega
      have hub6 : p6 ≤ 240 := by
        by_contra hgt
        have h6 : 241 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 243 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 245 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 70360838446899 * 241 * 243 * 245 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 70360838446899 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 70360838446899) (s5 := 139131284880384) (lo6 := 88) (ub6 := 240)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t6_2_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 31 ^ 2 = 2181185991853869 := by norm_num
      have hs : 5856 * powSum 11 6 * powSum 19 2 * powSum 31 2 = 4317417683944416 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 97 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2181185991853869 - 4317417683944416)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4317417683944416 < 2 * 2181185991853869) hdef6)
        have hval : 4317417683944416 / (2 * 2181185991853869 - 4317417683944416) + 1 = 97 := by norm_num
        omega
      have h6 : 97 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 99 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 101 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2181185991853869 * 97 * 99 * 101 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2181185991853869 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2014371068382876952749 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 31 ^ 6 = 2014371068382876952749 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 31 ^ 1 = 1336855930491081 := by norm_num
      have hs : 5856 * powSum 11 6 * powSum 19 3 * powSum 31 1 = 2643859586703360 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 89 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1336855930491081 - 2643859586703360)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2643859586703360 < 2 * 1336855930491081) hdef6)
        have hval : 2643859586703360 / (2 * 1336855930491081 - 2643859586703360) + 1 = 89 := by norm_num
        omega
      have h6 : 89 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 91 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 93 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1336855930491081 * 89 * 91 * 93 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1336855930491081 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 41442533845223511 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 31 ^ 2 = 41442533845223511 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 38273050299274662102231 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 31 ^ 6 = 38273050299274662102231 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 25400262679330539 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 25400262679330539 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 31 ^ eb := by
        rw [show 25400262679330539 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 9169494827238324579 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 9169494827238324579 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 6 * 31 ^ eb := by
        rw [show 9169494827238324579 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 174220401717528167001 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 174220401717528167001 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 7 * 31 ^ eb := by
        rw [show 174220401717528167001 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 7 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_7 {n ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7) (heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6)
    (hn_eq : n = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot13_s7 : ¬ 13 ∣ 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot19_s7 : ¬ 19 ∣ 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hnot31_s7 : ¬ 31 ∣ 5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
      (5856 * powSum 11 7 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) = true := by
  rcases hea_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 31 ^ 1 = 40735222258731 := by norm_num
      have hs : 5856 * powSum 11 7 * powSum 19 1 * powSum 31 1 = 80338278481920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 71 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 40735222258731 - 80338278481920)
          (deficient_lower_p hp6.pos he6 (by norm_num : 80338278481920 < 2 * 40735222258731) hdef6)
        have hval : 80338278481920 / (2 * 40735222258731 - 80338278481920) + 1 = 71 := by norm_num
        omega
      have hub6 : p6 ≤ 213 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 80338278481920 < 2 * 40735222258731) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 40735222258731) (s5 := 80338278481920) (lo6 := 71) (ub6 := 213)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t7_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 31 ^ 2 = 1262791890020661 := by norm_num
      have hs : 5856 * powSum 11 7 * powSum 19 1 * powSum 31 2 = 2492997204142080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 77 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1262791890020661 - 2492997204142080)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2492997204142080 < 2 * 1262791890020661) hdef6)
        have hval : 2492997204142080 / (2 * 1262791890020661 - 2492997204142080) + 1 = 77 := by norm_num
        omega
      have hub6 : p6 ≤ 90 := by
        by_contra hgt
        have h6 : 91 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 93 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 95 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1262791890020661 * 91 * 93 * 95 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1262791890020661 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1262791890020661) (s5 := 2492997204142080) (lo6 := 77) (ub6 := 90)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t7_1_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1166214829063770867381 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 31 ^ 6 = 1166214829063770867381 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases heb_or with rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 31 ^ 1 = 773969222915889 := by norm_num
      have hs : 5856 * powSum 11 7 * powSum 19 2 * powSum 31 1 = 1530444205080576 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7; rw [hw] at hn_eq
      have hlo6 : 88 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 773969222915889 - 1530444205080576)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1530444205080576 < 2 * 773969222915889) hdef6)
        have hval : 1530444205080576 / (2 * 773969222915889 - 1530444205080576) + 1 = 88 := by norm_num
        omega
      have hub6 : p6 ≤ 106 := by
        by_contra hgt
        have h6 : 107 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 109 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 111 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 773969222915889 * 107 * 109 * 111 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 773969222915889 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 773969222915889) (s5 := 1530444205080576) (lo6 := 88) (ub6 := 106)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
        (fun hlo hub => ok_t7_2_1_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 23993045910392559 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 31 ^ 2 = 23993045910392559 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 22158081752211646480239 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 31 ^ 6 = 22158081752211646480239 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 14705415235401891 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 14705415235401891 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 31 ^ eb := by
        rw [show 14705415235401891 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 279402889472635929 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 279402889472635929 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 4 * 31 ^ eb := by
        rw [show 279402889472635929 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 100864443099621570369 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 100864443099621570369 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 6 * 31 ^ eb := by
        rw [show 100864443099621570369 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have heb_ge : 1 ≤ eb := by rcases heb_or with rfl | rfl | rfl <;> omega
    have hb : 31 ^ 1 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1916424418892809837011 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 1916424418892809837011 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 7 * 31 ^ eb := by
        rw [show 1916424418892809837011 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 7 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ hb
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])


lemma check_all_triples {n w7 s7 e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (he3_big : ¬ 9 ≤ e3) (hea_big : ¬ 8 ≤ ea) (heb_big : ¬ 7 ≤ eb)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 5856 * powSum 11 e3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 5856 * powSum 11 e3 * powSum 19 ea * powSum 31 eb < 2 * (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb))
    (hdef6 : 5856 * powSum 11 e3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 < 2 * (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot13_s7 : ¬ 13 ∣ s7)
    (hnot19_s7 : ¬ 19 ∣ s7) (hnot31_s7 : ¬ 31 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have hea_ne5 : ea ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 19 5 := ⟨373380, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have heb_ne3 : eb ≠ 3 := by
    rintro rfl; have hq : 13 ∣ powSum 31 3 := ⟨2368, by simp only [powSum]⟩
    exact hnot13_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have heb_ne4 : eb ≠ 4 := by
    rintro rfl; have hq : 11 ∣ powSum 31 4 := ⟨86755, by simp only [powSum]⟩
    exact hnot11_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have heb_ne5 : eb ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 31 5 := ⟨4226208, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have hea_or : ea = 1 ∨ ea = 2 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := split_ea hea hea_big hea_ne5
  have heb_or : eb = 1 ∨ eb = 2 ∨ eb = 6 := split_eb heb heb_big heb_ne3 heb_ne4 heb_ne5
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  rcases he3_or with rfl | rfl | rfl | rfl | rfl
  · exact check_e3_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
  · exact check_e3_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
  · exact check_e3_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
  · exact check_e3_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7
  · exact check_e3_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hea_or heb_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot13_s7 hnot19_s7 hnot31_s7

/- ## Section 5: `CovBad BAD39039` lifting across `11^(e3-1)`, `19^ea`, `31^eb`, `p6^e6`, `p7^e7` -/

lemma coprime_39039e_gt13 {q : ℕ} (e3 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ 2) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w5_gt_pb {q : ℕ} (e3 ea eb : ℕ) (hq : q.Prime) (hqpb : 31 < q) :
    Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_39039e_gt13 e3 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq (by omega)))
    (coprime_pow_prime_of_lt (by norm_num) hq hqpb)

lemma covBad_of_w7 {n e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD39039 (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7) U7 ∧
      79 * (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w4 := 3 * 7 * 11 ^ e3 * 13 ^ 2
  set U4 := 11 ^ (e3 - 1) * 31202
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_39039_e11 e3 he3
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pow_pos (by decide) e3)) (by decide)
  have hU4_ge : 31202 ≤ U4 := Nat.le_mul_of_pos_left 31202 (pow_pos (by decide) _)
  have hrat4 : 79 * w4 ≤ 100 * U4 := by
    have hbase : 79 * 39039 ≤ 100 * 31202 := by norm_num
    have h1 := Nat.mul_le_mul_left (11 ^ (e3 - 1)) hbase
    have hm : 11 ^ (e3 - 1) * 39039 = w4 := by
      have hp11 : 11 ^ (e3 - 1) * 11 ^ 1 = 11 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      calc 11 ^ (e3 - 1) * 39039 = 3 * 7 * (11 ^ (e3 - 1) * 11 ^ 1) * 13 ^ 2 := by ring
        _ = 3 * 7 * 11 ^ e3 * 13 ^ 2 := by rw [hp11]
    linarith only [h1, show 11 ^ (e3 - 1) * (79 * 39039) = 79 * w4 by rw [← hm]; ring,
      show 11 ^ (e3 - 1) * (100 * 31202) = 100 * U4 by dsimp only [U4]; ring]
  have hpa_pr : Nat.Prime 19 := by norm_num
  have hpb_pr : Nat.Prime 31 := by norm_num
  have hcov_a := covBad_lift_new_prime_pow hpa_pr hw4_pos
    (coprime_39039e_gt13 e3 hpa_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 19 + 30 ≤ U4) ea
  set wa := w4 * 19 ^ ea
  set Ua := 19 ^ ea * U4
  have hwa_pos : 0 < wa := Nat.mul_pos hw4_pos (pow_pos (by decide) ea)
  have hap : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
  have hUa_ge : 19 * 31202 ≤ Ua := Nat.mul_le_mul hap hU4_ge
  have hrat_a : 79 * wa ≤ 100 * Ua := by
    have h1 := Nat.mul_le_mul_left (19 ^ ea) hrat4
    linarith only [h1, show 19 ^ ea * (79 * w4) = 79 * wa by dsimp [wa]; ring,
      show 19 ^ ea * (100 * U4) = 100 * Ua by dsimp [Ua]; ring]
  have hcop_ab : Nat.Coprime wa 31 :=
    Nat.Coprime.mul_left (coprime_39039e_gt13 e3 hpb_pr (by norm_num))
      (coprime_pow_prime_of_lt hpa_pr hpb_pr (by norm_num))
  have hcov5 := covBad_lift_new_prime_pow hpb_pr hwa_pos hcop_ab hcov_a
    bad_le_39039 bad_run_39039 (by linarith only [hUa_ge] : (2 + 1) * 31 + 30 ≤ Ua) eb
  set w5 := wa * 31 ^ eb
  set U5 := 31 ^ eb * Ua
  have hw5_pos : 0 < w5 := Nat.mul_pos hwa_pos (pow_pos (by decide) eb)
  have hrat5 : 79 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (31 ^ eb) hrat_a
    linarith only [h1, show 31 ^ eb * (79 * wa) = 79 * w5 by dsimp [w5]; ring,
      show 31 ^ eb * (100 * Ua) = 100 * U5 by dsimp [U5]; ring]
  have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
  have hbp : 31 ≤ 31 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 31
  have hw5_ge : 22993971 ≤ w5 := by
    have h1 : 3 * 7 * 11 * 13 ^ 2 * 19 * 31 ≤ w5 := by
      dsimp only [w5, wa, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left (3 * 7) h3p)) hap) hbp
    have h2 : 22993971 = 3 * 7 * 11 * 13 ^ 2 * 19 * 31 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 18377978 ≤ U5 := by
    have h1 : 31 * (19 * 31202) ≤ U5 := Nat.mul_le_mul hbp hUa_ge
    have h2 : 18377978 = 31 * (19 * 31202) := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e3 ea eb hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e3 ea eb hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 35500 := by
    by_contra hge
    have hge' : 35500 ≤ p6 := not_lt.mp hge
    have h1 : 35500 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 35500 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 35500 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 22993971 * 35500 * 35500 * 35500 ≤ n := by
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
  have hw6_ge : 1402632231 ≤ w6 := by
    have h1 : 22993971 * 61 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 1402632231 = 22993971 * 61 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 850000 := by
    by_contra hge
    have hge' : 850000 ≤ p7 := not_lt.mp hge
    have h1 : 850000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 850000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 1402632231 * 850000 * 850000 ≤ n := by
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

/- ## Section 6: Main assembly for `39039_19_31` -/

lemma main_factored {n e3 ea eb p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 1 ≤ e3) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he3_big : 9 ≤ e3
  · exfalso
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have hb : 31 ≤ 31 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 31
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 * 31 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left (3 * 7) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases hea_big : 8 ≤ ea
  · exfalso
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 19 ^ 8 ≤ 19 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 19) hea_big
    have hb : 31 ≤ 31 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 31
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 * 13 ^ 2 * 19 ^ 8 * 31 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left (3 * 7) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases heb_big : 7 ≤ eb
  · exfalso
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have hb : 31 ^ 7 ≤ 31 ^ eb := Nat.pow_le_pow_right (by decide : 0 < 31) heb_big
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 * 13 ^ 2 * 19 * 31 ^ 7 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left (3 * 7) h3)) ha) hb) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea * 31 ^ eb
  set s5 := 5856 * powSum 11 e3 * powSum 19 ea * powSum 31 eb
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide))
      (pow_pos (by decide) e3)) (by decide)) (pow_pos (by decide) ea)) (pow_pos (by decide) eb)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pb e3 ea eb hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pb e3 ea eb hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_pb e3 ea eb hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hpa_pr : Nat.Prime 19 := by norm_num
  have hpb_pr : Nat.Prime 31 := by norm_num
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime 3 7 := (Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)
    have hc2 : Nat.Coprime (3 * 7) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 * 11 ^ e3) (13 ^ 2) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 2
    have hc4 : Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ 2) (19 ^ ea) :=
      (coprime_39039e_gt13 e3 hpa_pr (by norm_num)).pow_right ea
    have hc5 : Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ 2 * 19 ^ ea) (31 ^ eb) :=
      (Nat.Coprime.mul_left (coprime_39039e_gt13 e3 hpb_pr (by norm_num))
        (coprime_pow_prime_of_lt hpa_pr hpb_pr (by norm_num))).pow_right eb
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc5, sigma_mul_coprime hc4, sigma_mul_coprime hc3,
      sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
    have h13 : sigma 1 (13 ^ 2) = 183 := by have := (powSum_eq_sigma (by decide : Nat.Prime 13) 2).symm; simpa [powSum] using this
    rw [h3, h7, h13, ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma hpa_pr, ← powSum_eq_sigma hpb_pr]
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
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h13_w7 : 13 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (⟨13, by norm_num⟩ : 13 ∣ 13 ^ 2) _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ ea := dvd_pow_self 19 (Nat.ne_of_gt hea)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h31_w7 : 31 ∣ w7 := by
    have hd : 31 ∣ 31 ^ eb := dvd_pow_self 31 (Nat.ne_of_gt heb)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have h3_odd : Odd 3 := ⟨1, by norm_num⟩
    have h7_odd : Odd 7 := ⟨3, by norm_num⟩
    have h11_odd : Odd 11 := ⟨5, by norm_num⟩
    have h13_odd : Odd (13 ^ 2) := ⟨84, by norm_num⟩
    have hpa_odd : Odd 19 := ⟨9, by norm_num⟩
    have hpb_odd : Odd 31 := ⟨15, by norm_num⟩
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((h3_odd.mul h7_odd).mul h11_odd.pow).mul h13_odd).mul hpa_odd.pow).mul hpb_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow)
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have h12_s7 : 12 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (⟨488, by norm_num⟩ : 12 ∣ 5856) _) _) _) _) _
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_6 : 2 * w7 - s7 = 6 := d7_eq6_of_le7 hodd_w7 h3_w7 h12_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 6 → ¬ q ∣ s7 := by
      intro q hqw hq6 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rw [hd7_6] at hqd; exact hq6 hqd
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 hea heb he3_big hea_big heb_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h7_w7 (by norm_num))
      (hnot_dvd h11_w7 (by norm_num))
      (hnot_dvd h13_w7 (by norm_num))
      (hnot_dvd h19_w7 (by norm_num))
      (hnot_dvd h31_w7 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he3 hea heb hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 88365830553 ≤ w7 := by
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have hap : 19 ≤ 19 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 19
    have hbp : 31 ≤ 31 ^ eb := Nat.le_self_pow (Nat.ne_of_gt heb) 31
    have h6p : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 7 * 11 * 13 ^ 2 * 19 * 31 * 61 * 63 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (13 ^ 2) (Nat.mul_le_mul_left (3 * 7) h3p)) hap) hbp) h6p) h7p
    have h2 : 88365830553 = 3 * 7 * 11 * 13 ^ 2 * 19 * 31 * 61 * 63 := by norm_num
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
    have hnot19_sn := hnot_sn h19_w7 (by norm_num) (by norm_num)
    have hnot31_sn := hnot_sn h31_w7 (by norm_num) (by norm_num)
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 hea heb he3_big hea_big heb_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot31_sn (dvd_mul_of_dvd_left h _))
    have hs7_30 : 30 < s7 := by
      have hpos : 1 ≤ powSum 11 e3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e3) (powSum_pos 19 ea))
          (powSum_pos 31 eb)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 5856 * (powSum 11 e3 * powSum 19 ea * powSum 31 eb * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    have hkill8 : hasKill39039 (powSum p8 e8) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot13_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot19_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot31_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_30 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, _, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, _, hx4e⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨x6, xs6, ⟨_, hx6p, hx6_le, _⟩, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  dsimp only at hx3_le hx5_le hx6_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  have he2 : x2.2 = 1 := (hx2e rfl).symm
  have he4 : x4.2 = 2 := (hx4e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 * 7 * 11 ^ x3.2 * 13 ^ 2 * 19 ^ x5.2 * 31 ^ x6.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p,
        he1, he2, he4]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx3_le hx5_le hx6_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox39039_19_31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 :=
  OMA.OddWeirdBox39039_19_31.main
