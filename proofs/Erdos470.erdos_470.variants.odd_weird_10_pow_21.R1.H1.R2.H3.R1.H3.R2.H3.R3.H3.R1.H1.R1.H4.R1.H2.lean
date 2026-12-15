import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H4_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R1.H4.R1.H2`

Proves `closes [(3, 1, true), (7, 1, false), (11, 1, false), (13, 4, true), (23, 1, false)] 25 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `3003 = 3 * 7 * 11 * 13`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`,
   `step = 2`, `U = 2342`, `77 * 3003 ≤ 100 * 2342`), lifted across `7^(e2-1)`, `11^(e3-1)`, `13^(e4-1)` via
   `ModCover(3003, 7/11/13)`, and unconditionally across `23^ea`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {2, 6, 26, 30}` checker:** Across the 64 surviving exponent tuples
   (with `7, 11, 23 ∤ s`, parity ruling out `5, 9`), proving `4 * p8 < w7` (`3 * p8 + 30 ≤ U7`) and
   eliminating all even `E ∈ BAD39039`.
-/

namespace OMA.OddWeirdBox3003_13p4_23_r3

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
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 23) 0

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
  else checkP7Pow w6 s6 p7 8 p7 (p7 + 1)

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
    checkB7Loop w6 s6 lo7 ub7 10 b7_0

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
    (h7 : s % 7 ≠ 0) (h11 : s % 11 ≠ 0) (hpa : s % 23 ≠ 0) :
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
  have hp7_chk := checkB7Loop_sound 10 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor23 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor23_false_of_prime hp7 hp7_23]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 8 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 8 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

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
    (hnot23 : ¬ 23 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot23 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot23 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `39039_13p4_23_r3` -/

theorem ok_t1_1_1_0 : checkBoxB6 151744593 285152256 25 47 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 47) :
    checkP6 151744593 285152256 25 47 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_0 _ hr

theorem ok_t1_1_3_0 : checkBoxB6 80272889697 151130695680 25 49 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 49) :
    checkP6 80272889697 151130695680 25 49 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_3_0 _ hr

theorem ok_t1_1_4_0 : checkBoxB6 1846276463031 3476017881984 25 49 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 49) :
    checkP6 1846276463031 3476017881984 25 49 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_0 _ hr

theorem ok_t1_1_6_0 : checkBoxB6 976680248943399 1838813744721792 25 49 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 49) :
    checkP6 976680248943399 1838813744721792 25 49 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_0 _ hr

theorem ok_t1_1_7_0 : checkBoxB6 22463645725698177 42292716140482560 25 33 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_7_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 33) :
    checkP6 22463645725698177 42292716140482560 25 33 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_7_0 _ hr

theorem ok_t1_3_1_0 : checkBoxB6 18361095753 34788575232 25 54 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 54) :
    checkP6 18361095753 34788575232 25 54 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_1_0 _ hr

theorem ok_t1_3_3_0 : checkBoxB6 9713019653337 18437944872960 25 56 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 56) :
    checkP6 9713019653337 18437944872960 25 56 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_3_0 _ hr

theorem ok_t1_3_4_0 : checkBoxB6 223399452026751 424074181602048 25 56 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 56) :
    checkP6 223399452026751 424074181602048 25 56 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_0 _ hr

theorem ok_t1_4_1_0 : checkBoxB6 201972053283 382698090240 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 201972053283 382698090240 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_0 _ hr

theorem ok_t1_4_3_0 : checkBoxB6 106843216186707 202829987827200 25 57 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 57) :
    checkP6 106843216186707 202829987827200 25 57 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_3_0 _ hr

theorem ok_t1_4_4_0 : checkBoxB6 2457393972294261 4665105665779360 25 57 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 57) :
    checkP6 2457393972294261 4665105665779360 25 57 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_0 _ hr

theorem ok_t1_6_1_0 : checkBoxB6 24438618447243 46306754071296 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 24438618447243 46306754071296 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_0 _ hr

theorem ok_t1_6_3_0 : checkBoxB6 12928029158591547 24542579657786880 25 40 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 40) :
    checkP6 12928029158591547 24542579657786880 25 40 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_3_0 _ hr

theorem ok_t1_7_1_0 : checkBoxB6 268824802919673 509374318546944 25 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 268824802919673 509374318546944 25 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_1_0 _ hr

theorem ok_t1_9_1_0 : checkBoxB6 32527801153280433 61634292829332480 25 29 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_9_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 29) :
    checkP6 32527801153280433 61634292829332480 25 29 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_9_1_0 _ hr

theorem ok_t2_1_1_0 : checkBoxB6 1062212151 2031709824 25 66 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 66) :
    checkP6 1062212151 2031709824 25 66 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_1_0 _ hr

theorem ok_t2_1_3_0 : checkBoxB6 561910227879 1076806206720 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 561910227879 1076806206720 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_3_0 _ hr

theorem ok_t2_1_4_0 : checkBoxB6 12923935241217 24766627409136 25 69 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 69) :
    checkP6 12923935241217 24766627409136 25 69 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_4_0 _ hr

theorem ok_t2_1_6_0 : checkBoxB6 6836761742603793 13101547931142768 25 50 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 50) :
    checkP6 6836761742603793 13101547931142768 25 50 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_1_6_0 _ hr

theorem ok_t2_3_1_0 : checkBoxB6 128527670271 247868598528 27 81 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 27 ≤ p6) (hub : p6 ≤ 81) :
    checkP6 128527670271 247868598528 27 81 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_1_0 _ hr

theorem ok_t2_3_3_0 : checkBoxB6 67991137573359 131370357219840 29 86 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 29 ≤ p6) (hub : p6 ≤ 86) :
    checkP6 67991137573359 131370357219840 29 86 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_3_0 _ hr

theorem ok_t2_3_4_0 : checkBoxB6 1563796164187257 3021528543914592 29 84 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 29 ≤ p6) (hub : p6 ≤ 84) :
    checkP6 1563796164187257 3021528543914592 29 84 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_3_4_0 _ hr

theorem ok_t2_4_1_0 : checkBoxB6 1413804372981 2726723892960 28 82 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 28 ≤ p6) (hub : p6 ≤ 82) :
    checkP6 1413804372981 2726723892960 28 82 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_1_0 _ hr

theorem ok_t2_4_3_0 : checkBoxB6 747902513306949 1445163663268800 29 86 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 29 ≤ p6) (hub : p6 ≤ 86) :
    checkP6 747902513306949 1445163663268800 29 86 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_3_0 _ hr

theorem ok_t2_4_4_0 : checkBoxB6 17201757806059827 33238877868677940 29 36 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_4_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 29 ≤ p6) (hub : p6 ≤ 36) :
    checkP6 17201757806059827 33238877868677940 29 36 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_4_4_0 _ hr

theorem ok_t2_6_1_0 : checkBoxB6 171070329130701 329935622757984 28 82 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 28 ≤ p6) (hub : p6 ≤ 82) :
    checkP6 171070329130701 329935622757984 28 82 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_6_1_0 _ hr

theorem ok_t2_7_1_0 : checkBoxB6 1881773620437711 3629292019646976 28 79 0 MOD210_COP = true := by decide +kernel
lemma ok_t2_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 28 ≤ p6) (hub : p6 ≤ 79) :
    checkP6 1881773620437711 3629292019646976 28 79 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t2_7_1_0 _ hr

theorem ok_t3_1_1_0 : checkBoxB6 7435485057 14257612800 25 70 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 70) :
    checkP6 7435485057 14257612800 25 70 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_0 _ hr

theorem ok_t3_1_3_0 : checkBoxB6 3933371595153 7556534784000 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 3933371595153 7556534784000 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_3_0 _ hr

theorem ok_t3_1_4_0 : checkBoxB6 90467546688519 173800894099200 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 90467546688519 173800894099200 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_0 _ hr

theorem ok_t3_1_6_0 : checkBoxB6 47857332198226551 91940687236089600 25 25 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 25) :
    checkP6 47857332198226551 91940687236089600 25 25 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_0 _ hr

theorem ok_t3_3_1_0 : checkBoxB6 899693691897 1739428761600 30 88 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 88) :
    checkP6 899693691897 1739428761600 30 88 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_0 _ hr

theorem ok_t3_3_3_0 : checkBoxB6 475937963013513 921897243648000 31 93 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 31 ≤ p6) (hub : p6 ≤ 93) :
    checkP6 475937963013513 921897243648000 31 93 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_3_0 _ hr

theorem ok_t3_3_4_0 : checkBoxB6 10946573149310799 21203709080102400 31 43 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 31 ≤ p6) (hub : p6 ≤ 43) :
    checkP6 10946573149310799 21203709080102400 31 43 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_0 _ hr

theorem ok_t3_4_1_0 : checkBoxB6 9896630610867 19134904512000 30 88 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 88) :
    checkP6 9896630610867 19134904512000 30 88 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_0 _ hr

theorem ok_t3_4_3_0 : checkBoxB6 5235317593148643 10141499391360000 31 55 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 31 ≤ p6) (hub : p6 ≤ 55) :
    checkP6 5235317593148643 10141499391360000 31 55 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_3_0 _ hr

theorem ok_t3_6_1_0 : checkBoxB6 1197492303914907 2315337703564800 30 88 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 88) :
    checkP6 1197492303914907 2315337703564800 30 88 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_1_0 _ hr

theorem ok_t3_7_1_0 : checkBoxB6 13172415343063977 25468715927347200 30 40 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 40) :
    checkP6 13172415343063977 25468715927347200 30 40 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_7_1_0 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 52048395399 99838933632 25 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 52048395399 99838933632 25 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 27533601166071 52914634824960 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 27533601166071 52914634824960 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr

theorem ok_t4_1_4_0 : checkBoxB6 633272826819633 1217040760929648 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 633272826819633 1217040760929648 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_0 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 6297855843279 12180349903104 30 88 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 88) :
    checkP6 6297855843279 12180349903104 30 88 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr

theorem ok_t4_3_3_0 : checkBoxB6 3331565741094591 6455585448645120 32 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 32 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 3331565741094591 6455585448645120 32 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_3_0 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 69276414276069 133992168845280 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 69276414276069 133992168845280 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr

theorem ok_t4_6_1_0 : checkBoxB6 8382446127404349 16213152269212512 30 47 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 47) :
    checkP6 8382446127404349 16213152269212512 30 47 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_0 _ hr

theorem ok_t5_1_1_0 : checkBoxB6 364338767793 698908179456 25 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 364338767793 698908179456 25 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_0 _ hr

theorem ok_t5_1_3_0 : checkBoxB6 192735208162497 370421335111680 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 192735208162497 370421335111680 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_3_0 _ hr

theorem ok_t5_1_4_0 : checkBoxB6 4432909787737431 8519719828742784 25 58 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 58) :
    checkP6 4432909787737431 8519719828742784 25 58 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_4_0 _ hr

theorem ok_t5_3_1_0 : checkBoxB6 44084990902953 85266797893632 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 44084990902953 85266797893632 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_1_0 _ hr

theorem ok_t5_3_3_0 : checkBoxB6 23320960187662137 45191402883624960 32 33 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 32 ≤ p6) (hub : p6 ≤ 33) :
    checkP6 23320960187662137 45191402883624960 32 33 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_3_0 _ hr

theorem ok_t5_4_1_0 : checkBoxB6 484934899932483 937993019178240 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 484934899932483 937993019178240 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_1_0 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 2550371374551 4892392900224 25 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 2550371374551 4892392900224 25 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr

theorem ok_t6_1_3_0 : checkBoxB6 1349146457137479 2592968237118720 25 74 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 74) :
    checkP6 1349146457137479 2592968237118720 25 74 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_3_0 _ hr

theorem ok_t6_1_4_0 : checkBoxB6 31030368514162017 59638473303434736 25 29 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 29) :
    checkP6 31030368514162017 59638473303434736 25 29 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_0 _ hr

theorem ok_t6_3_1_0 : checkBoxB6 308594936320671 596871933827328 30 89 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 89) :
    checkP6 308594936320671 596871933827328 30 89 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_0 _ hr

theorem ok_t6_4_1_0 : checkBoxB6 3394544299527381 6565998971508960 30 64 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 64) :
    checkP6 3394544299527381 6565998971508960 30 64 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_0 _ hr

theorem ok_t7_1_1_0 : checkBoxB6 17852599621857 34246785945600 25 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 17852599621857 34246785945600 25 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_0 _ hr

theorem ok_t7_1_3_0 : checkBoxB6 9444025199962353 18150796551168000 25 45 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 45) :
    checkP6 9444025199962353 18150796551168000 25 45 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_3_0 _ hr

theorem ok_t7_3_1_0 : checkBoxB6 2160164554244697 4178107885363200 30 75 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 75) :
    checkP6 2160164554244697 4178107885363200 30 75 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_1_0 _ hr

theorem ok_t7_4_1_0 : checkBoxB6 23761810096691667 45962040637824000 30 32 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 32) :
    checkP6 23761810096691667 45962040637824000 30 32 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_4_1_0 _ hr

theorem ok_t8_1_1_0 : checkBoxB6 124968197352999 239727537263232 25 71 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 71) :
    checkP6 124968197352999 239727537263232 25 71 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_0 _ hr

theorem ok_t8_3_1_0 : checkBoxB6 15121151879712879 29246759546114304 30 38 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 30 ≤ p6) (hub : p6 ≤ 38) :
    checkP6 15121151879712879 29246759546114304 30 38 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_1_0 _ hr

theorem ok_t10_1_1_0 : checkBoxB6 6123441670296951 11746649611050624 25 52 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 52) :
    checkP6 6123441670296951 11746649611050624 25 52 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_1_0 _ hr

theorem ok_t11_1_1_0 : checkBoxB6 42864091692078657 82226547312998400 25 26 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 25 ≤ p6) (hub : p6 ≤ 26) :
    checkP6 42864091692078657 82226547312998400 25 26 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_1_1_0 _ hr


lemma split_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 12 ≤ e2) (h9 : e2 ≠ 9) :
    e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 ∨ e2 = 11 := by
  have hlt : e2 < 12 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h9 | decide

lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 10 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := by
  have hlt : e3 < 10 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_ea {ea : ℕ} (hlo : 1 ≤ ea) (hhi : ¬ 8 ≤ ea) (h2 : ea ≠ 2) (h5 : ea ≠ 5) :
    ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := by
  have hlt : ea < 8 := Nat.lt_of_not_le hhi
  interval_cases ea <;> first | exact absurd rfl h2 | exact absurd rfl h5 | decide

lemma check_e2_1 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 1 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 1 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hea_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 151744593 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 285152256 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 47 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 285152256 < 2 * 151744593) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 151744593) (s5 := 285152256) (lo6 := 25) (ub6 := 47)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 80272889697 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 151130695680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 49 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 151130695680 < 2 * 80272889697) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 80272889697) (s5 := 151130695680) (lo6 := 25) (ub6 := 49)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 1846276463031 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 3476017881984 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 49 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 3476017881984 < 2 * 1846276463031) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1846276463031) (s5 := 3476017881984) (lo6 := 25) (ub6 := 49)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 23 ^ 6 = 976680248943399 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 23 6 = 1838813744721792 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 49 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1838813744721792 < 2 * 976680248943399) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 976680248943399) (s5 := 1838813744721792) (lo6 := 25) (ub6 := 49)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_1_6_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 1 * 13 ^ 4 * 23 ^ 7 = 22463645725698177 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 1 * powSum 13 4 * powSum 23 7 = 42292716140482560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 33 := by
        by_contra hgt
        have h6 : 34 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 36 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 38 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 22463645725698177 * 34 * 36 * 38 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 22463645725698177 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 22463645725698177) (s5 := 42292716140482560) (lo6 := 25) (ub6 := 33)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_1_7_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 118178310122151279 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 118178310122151279 ≤ 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 118178310122151279 = (3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 18361095753 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 34788575232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 54 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 34788575232 < 2 * 18361095753) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 18361095753) (s5 := 34788575232) (lo6 := 25) (ub6 := 54)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 23 ^ 3 = 9713019653337 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 23 3 = 18437944872960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 56 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 18437944872960 < 2 * 9713019653337) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 9713019653337) (s5 := 18437944872960) (lo6 := 25) (ub6 := 56)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 3 * 13 ^ 4 * 23 ^ 4 = 223399452026751 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 3 * powSum 13 4 * powSum 23 4 = 424074181602048 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 56 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 424074181602048 < 2 * 223399452026751) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 223399452026751) (s5 := 424074181602048) (lo6 := 25) (ub6 := 56)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_3_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1299961411343664069 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1299961411343664069 ≤ 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 1299961411343664069 = (3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 201972053283 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 382698090240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 382698090240 < 2 * 201972053283) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 201972053283) (s5 := 382698090240) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 23 ^ 3 = 106843216186707 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 23 3 = 202829987827200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 57 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 202829987827200 < 2 * 106843216186707) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 106843216186707) (s5 := 202829987827200) (lo6 := 25) (ub6 := 57)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 4 * 13 ^ 4 * 23 ^ 4 = 2457393972294261 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 4 * powSum 13 4 * powSum 23 4 = 4665105665779360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 57 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4665105665779360 < 2 * 2457393972294261) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2457393972294261) (s5 := 4665105665779360) (lo6 := 25) (ub6 := 57)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 297344670647605581 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 297344670647605581 ≤ 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 23 ^ ea := by
          rw [show 297344670647605581 = (3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 23 ^ 1 = 24438618447243 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 4 * powSum 23 1 = 46306754071296 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 46306754071296 < 2 * 24438618447243) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 24438618447243) (s5 := 46306754071296) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_6_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 1 * 11 ^ 6 * 13 ^ 4 * 23 ^ 3 = 12928029158591547 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 6 * powSum 13 4 * powSum 23 3 = 24542579657786880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 40 := by
        by_contra hgt
        have h6 : 41 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 43 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 45 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 12928029158591547 * 41 * 43 * 45 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12928029158591547 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 12928029158591547) (s5 := 24542579657786880) (lo6 := 25) (ub6 := 40)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_6_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 142208320744507017 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 142208320744507017 ≤ 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4 * 23 ^ ea := by
          rw [show 142208320744507017 = (3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 7 * 13 ^ 4 * 23 ^ 1 = 268824802919673 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 7 * powSum 13 4 * powSum 23 1 = 509374318546944 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 55 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 509374318546944 < 2 * 268824802919673) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 268824802919673) (s5 := 509374318546944) (lo6 := 25) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_7_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17207206810085349057 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 17207206810085349057 ≤ 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4 * 23 ^ ea := by
          rw [show 17207206810085349057 = (3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 1 * 11 ^ 9 * 13 ^ 4 * 23 ^ 1 = 32527801153280433 := by norm_num
      have hs : 4 * powSum 7 1 * powSum 11 9 * powSum 13 4 * powSum 23 1 = 61634292829332480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 29 := by
        by_contra hgt
        have h6 : 30 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 32 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 34 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 32527801153280433 * 30 * 32 * 34 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32527801153280433 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 32527801153280433) (s5 := 61634292829332480) (lo6 := 25) (ub6 := 29)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t1_9_1_p6 hp6 hlo hub)

lemma check_e2_2 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 9 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 227694608072963031 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 227694608072963031 ≤ 3 * 7 ^ 2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 227694608072963031 = (3 * 7 ^ 2) * 11 ^ 9 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl | rfl
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 23 ^ 7 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 157245520079887239 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 157245520079887239 ≤ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 157245520079887239 = (3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4) * 23 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 1062212151 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 2031709824 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 66 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2031709824 < 2 * 1062212151) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1062212151) (s5 := 2031709824) (lo6 := 25) (ub6 := 66)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 561910227879 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 1076806206720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1076806206720 < 2 * 561910227879) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 561910227879) (s5 := 1076806206720) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 12923935241217 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 24766627409136 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 69 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 24766627409136 < 2 * 12923935241217) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 12923935241217) (s5 := 24766627409136) (lo6 := 25) (ub6 := 69)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 4 * 23 ^ 6 = 6836761742603793 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 1 * powSum 13 4 * powSum 23 6 = 13101547931142768 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 50 := by
        by_contra hgt
        have h6 : 51 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 53 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 55 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 6836761742603793 * 51 * 53 * 55 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6836761742603793 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 6836761742603793) (s5 := 13101547931142768) (lo6 := 25) (ub6 := 50)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_1_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 827248170855058953 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 827248170855058953 ≤ 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 827248170855058953 = (3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 128527670271 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 247868598528 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 27 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 128527670271 - 247868598528)
          (deficient_lower_p hp6.pos he6 (by norm_num : 247868598528 < 2 * 128527670271) hdef6)
        have hval : 247868598528 / (2 * 128527670271 - 247868598528) + 1 = 27 := by norm_num
        omega
      have hub6 : p6 ≤ 81 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 247868598528 < 2 * 128527670271) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 128527670271) (s5 := 247868598528) (lo6 := 27) (ub6 := 81)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 4 * 23 ^ 3 = 67991137573359 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 3 * powSum 13 4 * powSum 23 3 = 131370357219840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 29 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 67991137573359 - 131370357219840)
          (deficient_lower_p hp6.pos he6 (by norm_num : 131370357219840 < 2 * 67991137573359) hdef6)
        have hval : 131370357219840 / (2 * 67991137573359 - 131370357219840) + 1 = 29 := by norm_num
        omega
      have hub6 : p6 ≤ 86 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 131370357219840 < 2 * 67991137573359) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 67991137573359) (s5 := 131370357219840) (lo6 := 29) (ub6 := 86)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 3 * 13 ^ 4 * 23 ^ 4 = 1563796164187257 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 3 * powSum 13 4 * powSum 23 4 = 3021528543914592 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 29 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1563796164187257 - 3021528543914592)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3021528543914592 < 2 * 1563796164187257) hdef6)
        have hval : 3021528543914592 / (2 * 1563796164187257 - 3021528543914592) + 1 = 29 := by norm_num
        omega
      have hub6 : p6 ≤ 84 := by
        by_contra hgt
        have h6 : 85 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 87 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 89 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1563796164187257 * 85 * 87 * 89 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1563796164187257 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1563796164187257) (s5 := 3021528543914592) (lo6 := 29) (ub6 := 84)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_3_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9099729879405648483 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 9099729879405648483 ≤ 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 9099729879405648483 = (3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 1413804372981 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 2726723892960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 28 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1413804372981 - 2726723892960)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2726723892960 < 2 * 1413804372981) hdef6)
        have hval : 2726723892960 / (2 * 1413804372981 - 2726723892960) + 1 = 28 := by norm_num
        omega
      have hub6 : p6 ≤ 82 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2726723892960 < 2 * 1413804372981) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1413804372981) (s5 := 2726723892960) (lo6 := 28) (ub6 := 82)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 4 * 23 ^ 3 = 747902513306949 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 4 * powSum 13 4 * powSum 23 3 = 1445163663268800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 29 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 747902513306949 - 1445163663268800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1445163663268800 < 2 * 747902513306949) hdef6)
        have hval : 1445163663268800 / (2 * 747902513306949 - 1445163663268800) + 1 = 29 := by norm_num
        omega
      have hub6 : p6 ≤ 86 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1445163663268800 < 2 * 747902513306949) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 747902513306949) (s5 := 1445163663268800) (lo6 := 29) (ub6 := 86)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_4_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 2 * 11 ^ 4 * 13 ^ 4 * 23 ^ 4 = 17201757806059827 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 4 * powSum 13 4 * powSum 23 4 = 33238877868677940 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 29 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 17201757806059827 - 33238877868677940)
          (deficient_lower_p hp6.pos he6 (by norm_num : 33238877868677940 < 2 * 17201757806059827) hdef6)
        have hval : 33238877868677940 / (2 * 17201757806059827 - 33238877868677940) + 1 = 29 := by norm_num
        omega
      have hub6 : p6 ≤ 36 := by
        by_contra hgt
        have h6 : 37 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 39 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 41 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 17201757806059827 * 37 * 39 * 41 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17201757806059827 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 17201757806059827) (s5 := 33238877868677940) (lo6 := 29) (ub6 := 36)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_4_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 90496204110140829 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 90496204110140829 ≤ 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 4 * 23 ^ ea := by
          rw [show 90496204110140829 = (3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 6 * 13 ^ 4 * 23 ^ 1 = 171070329130701 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 6 * powSum 13 4 * powSum 23 1 = 329935622757984 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 28 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 171070329130701 - 329935622757984)
          (deficient_lower_p hp6.pos he6 (by norm_num : 329935622757984 < 2 * 171070329130701) hdef6)
        have hval : 329935622757984 / (2 * 171070329130701 - 329935622757984) + 1 = 28 := by norm_num
        omega
      have hub6 : p6 ≤ 82 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 329935622757984 < 2 * 171070329130701) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 171070329130701) (s5 := 329935622757984) (lo6 := 28) (ub6 := 82)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_6_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 995458245211549119 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 995458245211549119 ≤ 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 4 * 23 ^ ea := by
          rw [show 995458245211549119 = (3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 2 * 11 ^ 7 * 13 ^ 4 * 23 ^ 1 = 1881773620437711 := by norm_num
      have hs : 4 * powSum 7 2 * powSum 11 7 * powSum 13 4 * powSum 23 1 = 3629292019646976 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 28 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1881773620437711 - 3629292019646976)
          (deficient_lower_p hp6.pos he6 (by norm_num : 3629292019646976 < 2 * 1881773620437711) hdef6)
        have hval : 3629292019646976 / (2 * 1881773620437711 - 3629292019646976) + 1 = 28 := by norm_num
        omega
      have hub6 : p6 ≤ 79 := by
        by_contra hgt
        have h6 : 80 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 82 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 84 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 1881773620437711 * 80 * 82 * 84 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1881773620437711 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1881773620437711) (s5 := 3629292019646976) (lo6 := 28) (ub6 := 79)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t2_7_1_p6 hp6 hlo hub)

lemma check_e2_3 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 3 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 9 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 9 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1593862256510741217 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 1593862256510741217 ≤ 3 * 7 ^ 3 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 1593862256510741217 = (3 * 7 ^ 3) * 11 ^ 9 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl | rfl
  · by_cases hea_cut : 7 ≤ ea
    · exfalso
      have ha : 23 ^ 7 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1100718640559210673 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1100718640559210673 ≤ 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 1100718640559210673 = (3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4) * 23 ^ 7 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 7435485057 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 14257612800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 70 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 14257612800 < 2 * 7435485057) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 7435485057) (s5 := 14257612800) (lo6 := 25) (ub6 := 70)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 3933371595153 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 7556534784000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 7556534784000 < 2 * 3933371595153) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 3933371595153) (s5 := 7556534784000) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 90467546688519 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 173800894099200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 173800894099200 < 2 * 90467546688519) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 90467546688519) (s5 := 173800894099200) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_1_4_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 1 * 13 ^ 4 * 23 ^ 6 = 47857332198226551 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 1 * powSum 13 4 * powSum 23 6 = 91940687236089600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 25 := by
        by_contra hgt
        have h6 : 26 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 28 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 30 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 47857332198226551 * 26 * 28 * 30 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 47857332198226551 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 47857332198226551) (s5 := 91940687236089600) (lo6 := 25) (ub6 := 25)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_1_6_p6 hp6 hlo hub)
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5790737195985412671 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 5790737195985412671 ≤ 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 5790737195985412671 = (3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 899693691897 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 1739428761600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 899693691897 - 1739428761600)
          (deficient_lower_p hp6.pos he6 (by norm_num : 1739428761600 < 2 * 899693691897) hdef6)
        have hval : 1739428761600 / (2 * 899693691897 - 1739428761600) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 88 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1739428761600 < 2 * 899693691897) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 899693691897) (s5 := 1739428761600) (lo6 := 30) (ub6 := 88)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 23 ^ 3 = 475937963013513 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 23 3 = 921897243648000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 31 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 475937963013513 - 921897243648000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 921897243648000 < 2 * 475937963013513) hdef6)
        have hval : 921897243648000 / (2 * 475937963013513 - 921897243648000) + 1 = 31 := by norm_num
        omega
      have hub6 : p6 ≤ 93 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 921897243648000 < 2 * 475937963013513) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 475937963013513) (s5 := 921897243648000) (lo6 := 31) (ub6 := 93)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_3_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 3 * 13 ^ 4 * 23 ^ 4 = 10946573149310799 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 3 * powSum 13 4 * powSum 23 4 = 21203709080102400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 31 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 10946573149310799 - 21203709080102400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 21203709080102400 < 2 * 10946573149310799) hdef6)
        have hval : 21203709080102400 / (2 * 10946573149310799 - 21203709080102400) + 1 = 31 := by norm_num
        omega
      have hub6 : p6 ≤ 43 := by
        by_contra hgt
        have h6 : 44 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 46 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 48 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 10946573149310799 * 44 * 46 * 48 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10946573149310799 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 10946573149310799) (s5 := 21203709080102400) (lo6 := 31) (ub6 := 43)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_3_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 120412304642418789 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 120412304642418789 ≤ 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 120412304642418789 = (3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 9896630610867 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 19134904512000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 9896630610867 - 19134904512000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 19134904512000 < 2 * 9896630610867) hdef6)
        have hval : 19134904512000 / (2 * 9896630610867 - 19134904512000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 88 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 19134904512000 < 2 * 9896630610867) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 9896630610867) (s5 := 19134904512000) (lo6 := 30) (ub6 := 88)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_4_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 3 * 11 ^ 4 * 13 ^ 4 * 23 ^ 3 = 5235317593148643 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 4 * powSum 13 4 * powSum 23 3 = 10141499391360000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 31 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5235317593148643 - 10141499391360000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 10141499391360000 < 2 * 5235317593148643) hdef6)
        have hval : 10141499391360000 / (2 * 5235317593148643 - 10141499391360000) + 1 = 31 := by norm_num
        omega
      have hub6 : p6 ≤ 55 := by
        by_contra hgt
        have h6 : 56 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 58 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 60 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 5235317593148643 * 56 * 58 * 60 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5235317593148643 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 5235317593148643) (s5 := 10141499391360000) (lo6 := 31) (ub6 := 55)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_4_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 633473428770985803 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 633473428770985803 ≤ 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4 * 23 ^ ea := by
          rw [show 633473428770985803 = (3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 6 * 13 ^ 4 * 23 ^ 1 = 1197492303914907 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 6 * powSum 13 4 * powSum 23 1 = 2315337703564800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1197492303914907 - 2315337703564800)
          (deficient_lower_p hp6.pos he6 (by norm_num : 2315337703564800 < 2 * 1197492303914907) hdef6)
        have hval : 2315337703564800 / (2 * 1197492303914907 - 2315337703564800) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 88 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2315337703564800 < 2 * 1197492303914907) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1197492303914907) (s5 := 2315337703564800) (lo6 := 30) (ub6 := 88)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_6_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6968207716480843833 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 6968207716480843833 ≤ 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4 * 23 ^ ea := by
          rw [show 6968207716480843833 = (3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 3 * 11 ^ 7 * 13 ^ 4 * 23 ^ 1 = 13172415343063977 := by norm_num
      have hs : 4 * powSum 7 3 * powSum 11 7 * powSum 13 4 * powSum 23 1 = 25468715927347200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 13172415343063977 - 25468715927347200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 25468715927347200 < 2 * 13172415343063977) hdef6)
        have hval : 25468715927347200 / (2 * 13172415343063977 - 25468715927347200) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 40 := by
        by_contra hgt
        have h6 : 41 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 43 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 45 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 13172415343063977 * 41 * 43 * 45 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 13172415343063977 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 13172415343063977) (s5 := 25468715927347200) (lo6 := 30) (ub6 := 40)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t3_7_1_p6 hp6 hlo hub)

lemma check_e2_4 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 4 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 7 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 7 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 92206907401447839 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 92206907401447839 ≤ 3 * 7 ^ 4 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 92206907401447839 = (3 * 7 ^ 4) * 11 ^ 7 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 335001325387585857 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 335001325387585857 ≤ 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 335001325387585857 = (3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 52048395399 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 99838933632 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 99838933632 < 2 * 52048395399) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 52048395399) (s5 := 99838933632) (lo6 := 25) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 27533601166071 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 52914634824960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 52914634824960 < 2 * 27533601166071) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 27533601166071) (s5 := 52914634824960) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 633272826819633 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 1217040760929648 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 1217040760929648 < 2 * 633272826819633) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 633272826819633) (s5 := 1217040760929648) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 76626012045175593 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 76626012045175593 ≤ 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 76626012045175593 = (3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 6297855843279 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 12180349903104 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6297855843279 - 12180349903104)
          (deficient_lower_p hp6.pos he6 (by norm_num : 12180349903104 < 2 * 6297855843279) hdef6)
        have hval : 12180349903104 / (2 * 6297855843279 - 12180349903104) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 88 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 12180349903104 < 2 * 6297855843279) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 6297855843279) (s5 := 12180349903104) (lo6 := 30) (ub6 := 88)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 4 * 11 ^ 3 * 13 ^ 4 * 23 ^ 3 = 3331565741094591 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 3 * powSum 13 4 * powSum 23 3 = 6455585448645120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 32 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3331565741094591 - 6455585448645120)
          (deficient_lower_p hp6.pos he6 (by norm_num : 6455585448645120 < 2 * 3331565741094591) hdef6)
        have hval : 6455585448645120 / (2 * 3331565741094591 - 6455585448645120) + 1 = 32 := by norm_num
        omega
      have hub6 : p6 ≤ 64 := by
        by_contra hgt
        have h6 : 65 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 67 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 69 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3331565741094591 * 65 * 67 * 69 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3331565741094591 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3331565741094591) (s5 := 6455585448645120) (lo6 := 32) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_3_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 842886132496931523 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 842886132496931523 ≤ 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 842886132496931523 = (3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 69276414276069 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 133992168845280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 69276414276069 - 133992168845280)
          (deficient_lower_p hp6.pos he6 (by norm_num : 133992168845280 < 2 * 69276414276069) hdef6)
        have hval : 133992168845280 / (2 * 69276414276069 - 133992168845280) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 133992168845280 < 2 * 69276414276069) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 69276414276069) (s5 := 133992168845280) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_4_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4 * 23 ^ 3 = 36647223152040501 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 4 * powSum 13 4 * powSum 23 3 = 71015849487998400 := by simp only [powSum]
      rw [hw, hs] at hdef6; rw [hw] at hn_eq
      have hlo6 : 32 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 36647223152040501 - 71015849487998400)
          (deficient_lower_p hp6.pos he6 (by norm_num : 71015849487998400 < 2 * 36647223152040501) hdef6)
        have hval : 71015849487998400 / (2 * 36647223152040501 - 71015849487998400) + 1 = 32 := by norm_num
        omega
      have h6 : 32 ≤ p6 ^ e6 := le_trans hlo6 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 34 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 36 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 36647223152040501 * 32 * 34 * 36 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 36647223152040501 h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4434314001396900621 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 4434314001396900621 ≤ 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4 * 23 ^ ea := by
          rw [show 4434314001396900621 = (3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 4 * 11 ^ 6 * 13 ^ 4 * 23 ^ 1 = 8382446127404349 := by norm_num
      have hs : 4 * powSum 7 4 * powSum 11 6 * powSum 13 4 * powSum 23 1 = 16213152269212512 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 8382446127404349 - 16213152269212512)
          (deficient_lower_p hp6.pos he6 (by norm_num : 16213152269212512 < 2 * 8382446127404349) hdef6)
        have hval : 16213152269212512 / (2 * 8382446127404349 - 16213152269212512) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 47 := by
        by_contra hgt
        have h6 : 48 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 50 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 52 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 8382446127404349 * 48 * 50 * 52 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8382446127404349 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 8382446127404349) (s5 := 16213152269212512) (lo6 := 30) (ub6 := 47)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t4_6_1_p6 hp6 hlo hub)

lemma check_e2_5 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 5 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 6 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 58677122891830443 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 58677122891830443 ≤ 3 * 7 ^ 5 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 58677122891830443 = (3 * 7 ^ 5) * 11 ^ 6 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2345009277713100999 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 2345009277713100999 ≤ 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 2345009277713100999 = (3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 364338767793 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 698908179456 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 698908179456 < 2 * 364338767793) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 364338767793) (s5 := 698908179456) (lo6 := 25) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 192735208162497 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 370421335111680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 370421335111680 < 2 * 192735208162497) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 192735208162497) (s5 := 370421335111680) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 4432909787737431 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 8519719828742784 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 58 := by
        by_contra hgt
        have h6 : 59 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 61 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 63 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 4432909787737431 * 59 * 61 * 63 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4432909787737431 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 4432909787737431) (s5 := 8519719828742784) (lo6 := 25) (ub6 := 58)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 536382084316229151 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 536382084316229151 ≤ 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 536382084316229151 = (3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 44084990902953 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 85266797893632 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 44084990902953 - 85266797893632)
          (deficient_lower_p hp6.pos he6 (by norm_num : 85266797893632 < 2 * 44084990902953) hdef6)
        have hval : 85266797893632 / (2 * 44084990902953 - 85266797893632) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 85266797893632 < 2 * 44084990902953) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 44084990902953) (s5 := 85266797893632) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_3_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 5 * 11 ^ 3 * 13 ^ 4 * 23 ^ 3 = 23320960187662137 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 3 * powSum 13 4 * powSum 23 3 = 45191402883624960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 32 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 23320960187662137 - 45191402883624960)
          (deficient_lower_p hp6.pos he6 (by norm_num : 45191402883624960 < 2 * 23320960187662137) hdef6)
        have hval : 45191402883624960 / (2 * 23320960187662137 - 45191402883624960) + 1 = 32 := by norm_num
        omega
      have hub6 : p6 ≤ 33 := by
        by_contra hgt
        have h6 : 34 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 36 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 38 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 23320960187662137 * 34 * 36 * 38 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 23320960187662137 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 23320960187662137) (s5 := 45191402883624960) (lo6 := 32) (ub6 := 33)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_3_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 256530562064283507 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 256530562064283507 ≤ 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 256530562064283507 = (3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 5 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 484934899932483 := by norm_num
      have hs : 4 * powSum 7 5 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 937993019178240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 484934899932483 - 937993019178240)
          (deficient_lower_p hp6.pos he6 (by norm_num : 937993019178240 < 2 * 484934899932483) hdef6)
        have hval : 937993019178240 / (2 * 484934899932483 - 937993019178240) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 937993019178240 < 2 * 484934899932483) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 484934899932483) (s5 := 937993019178240) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t5_4_1_p6 hp6 hlo hub)

lemma check_e2_6 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 6 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 6 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 410739860242813101 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 410739860242813101 ≤ 3 * 7 ^ 6 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 410739860242813101 = (3 * 7 ^ 6) * 11 ^ 6 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl
  · by_cases hea_cut : 6 ≤ ea
    · exfalso
      have ha : 23 ^ 6 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16415064943991706993 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 16415064943991706993 ≤ 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 16415064943991706993 = (3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4) * 23 ^ 6 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 ∨ ea = 4 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl | rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 2550371374551 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 4892392900224 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 4892392900224 < 2 * 2550371374551) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2550371374551) (s5 := 4892392900224) (lo6 := 25) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t6_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 1349146457137479 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 2592968237118720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 74 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 2592968237118720 < 2 * 1349146457137479) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1349146457137479) (s5 := 2592968237118720) (lo6 := 25) (ub6 := 74)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t6_1_3_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 6 * 11 ^ 1 * 13 ^ 4 * 23 ^ 4 = 31030368514162017 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 1 * powSum 13 4 * powSum 23 4 = 59638473303434736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 29 := by
        by_contra hgt
        have h6 : 30 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 32 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 34 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 31030368514162017 * 30 * 32 * 34 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 31030368514162017 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 31030368514162017) (s5 := 59638473303434736) (lo6 := 25) (ub6 := 29)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t6_1_4_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 163246721313634959 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 163246721313634959 ≤ 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 163246721313634959 = (3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 308594936320671 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 596871933827328 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 308594936320671 - 596871933827328)
          (deficient_lower_p hp6.pos he6 (by norm_num : 596871933827328 < 2 * 308594936320671) hdef6)
        have hval : 596871933827328 / (2 * 308594936320671 - 596871933827328) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 89 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 596871933827328 < 2 * 308594936320671) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 308594936320671) (s5 := 596871933827328) (lo6 := 30) (ub6 := 89)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t6_3_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1795713934449984549 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1795713934449984549 ≤ 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 1795713934449984549 = (3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 3394544299527381 := by norm_num
      have hs : 4 * powSum 7 6 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 6565998971508960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3394544299527381 - 6565998971508960)
          (deficient_lower_p hp6.pos he6 (by norm_num : 6565998971508960 < 2 * 3394544299527381) hdef6)
        have hval : 6565998971508960 / (2 * 3394544299527381 - 6565998971508960) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 64 := by
        by_contra hgt
        have h6 : 65 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 67 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 69 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 3394544299527381 * 65 * 67 * 69 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3394544299527381 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3394544299527381) (s5 := 6565998971508960) (lo6 := 30) (ub6 := 64)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t6_4_1_p6 hp6 hlo hub)

lemma check_e2_7 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 7 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 6 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2875179021699691707 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 2875179021699691707 ≤ 3 * 7 ^ 7 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 2875179021699691707 = (3 * 7 ^ 7) * 11 ^ 6 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl | rfl
  · by_cases hea_cut : 4 ≤ ea
    · exfalso
      have ha : 23 ^ 4 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 217212579599134119 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 217212579599134119 ≤ 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 217212579599134119 = (3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4) * 23 ^ 4 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 ∨ ea = 3 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl | rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 17852599621857 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 34246785945600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 34246785945600 < 2 * 17852599621857) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 17852599621857) (s5 := 34246785945600) (lo6 := 25) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t7_1_1_p6 hp6 hlo hub)
    · have hw : 3 * 7 ^ 7 * 11 ^ 1 * 13 ^ 4 * 23 ^ 3 = 9444025199962353 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 1 * powSum 13 4 * powSum 23 3 = 18150796551168000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 45 := by
        by_contra hgt
        have h6 : 46 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 48 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 50 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 9444025199962353 * 46 * 48 * 50 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9444025199962353 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 9444025199962353) (s5 := 18150796551168000) (lo6 := 25) (ub6 := 45)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t7_1_3_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1142727049195444713 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 1142727049195444713 ≤ 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 1142727049195444713 = (3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 2160164554244697 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 4178107885363200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2160164554244697 - 4178107885363200)
          (deficient_lower_p hp6.pos he6 (by norm_num : 4178107885363200 < 2 * 2160164554244697) hdef6)
        have hval : 4178107885363200 / (2 * 2160164554244697 - 4178107885363200) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 75 := by
        by_contra hgt
        have h6 : 76 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 78 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 80 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 2160164554244697 * 76 * 78 * 80 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2160164554244697 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2160164554244697) (s5 := 4178107885363200) (lo6 := 30) (ub6 := 75)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t7_3_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12569997541149891843 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 12569997541149891843 ≤ 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4 * 23 ^ ea := by
          rw [show 12569997541149891843 = (3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 7 * 11 ^ 4 * 13 ^ 4 * 23 ^ 1 = 23761810096691667 := by norm_num
      have hs : 4 * powSum 7 7 * powSum 11 4 * powSum 13 4 * powSum 23 1 = 45962040637824000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 23761810096691667 - 45962040637824000)
          (deficient_lower_p hp6.pos he6 (by norm_num : 45962040637824000 < 2 * 23761810096691667) hdef6)
        have hval : 45962040637824000 / (2 * 23761810096691667 - 45962040637824000) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 32 := by
        by_contra hgt
        have h6 : 33 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 35 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 37 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 23761810096691667 * 33 * 35 * 37 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 23761810096691667 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 23761810096691667) (s5 := 45962040637824000) (lo6 := 30) (ub6 := 32)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t7_4_1_p6 hp6 hlo hub)

lemma check_e2_8 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 8 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 4 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 4 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 166332670676841669 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 166332670676841669 ≤ 3 * 7 ^ 8 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 166332670676841669 = (3 * 7 ^ 8) * 11 ^ 4 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 ∨ e3 = 3 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl | rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 66108176399736471 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 66108176399736471 ≤ 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 66108176399736471 = (3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 8 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 124968197352999 := by norm_num
      have hs : 4 * powSum 7 8 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 239727537263232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 71 := p6_ub_of_ab3 hp6 hp7 hp8 hp67 hp78 (by norm_num : 239727537263232 < 2 * 124968197352999) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 124968197352999) (s5 := 239727537263232) (lo6 := 25) (ub6 := 71)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t8_1_1_p6 hp6 hlo hub)
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7999089344368112991 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 7999089344368112991 ≤ 3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 4 * 23 ^ ea := by
          rw [show 7999089344368112991 = (3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 8 * 11 ^ 3 * 13 ^ 4 * 23 ^ 1 = 15121151879712879 := by norm_num
      have hs : 4 * powSum 7 8 * powSum 11 3 * powSum 13 4 * powSum 23 1 = 29246759546114304 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 30 ≤ p6 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 15121151879712879 - 29246759546114304)
          (deficient_lower_p hp6.pos he6 (by norm_num : 29246759546114304 < 2 * 15121151879712879) hdef6)
        have hval : 29246759546114304 / (2 * 15121151879712879 - 29246759546114304) + 1 = 30 := by norm_num
        omega
      have hub6 : p6 ≤ 38 := by
        by_contra hgt
        have h6 : 39 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 41 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 43 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 15121151879712879 * 39 * 41 * 43 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15121151879712879 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 15121151879712879) (s5 := 29246759546114304) (lo6 := 30) (ub6 := 38)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t8_3_1_p6 hp6 hlo hub)

lemma check_e2_10 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 10 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 3 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 3 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 740936442105931071 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 740936442105931071 ≤ 3 * 7 ^ 10 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 740936442105931071 = (3 * 7 ^ 10) * 11 ^ 3 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3239300643587087079 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 3239300643587087079 ≤ 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 3239300643587087079 = (3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 10 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 6123441670296951 := by norm_num
      have hs : 4 * powSum 7 10 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 11746649611050624 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 52 := by
        by_contra hgt
        have h6 : 53 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 55 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 57 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 6123441670296951 * 53 * 55 * 57 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6123441670296951 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 6123441670296951) (s5 := 11746649611050624) (lo6 := 25) (ub6 := 52)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t10_1_1_p6 hp6 hlo hub)

lemma check_e2_11 {n e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9) (hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7)
    (hn_eq : n = 3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (_hdef5 : 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 < 2 * (3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot11_s7 : ¬ 11 ∣ 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hnot23_s7 : ¬ 23 ∣ 4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) :
    checkW7 p7 (3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
      (4 * powSum 7 11 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) = true := by
  by_cases he3_cut : 3 ≤ e3
  · exfalso
    have hea_ge : 1 ≤ ea := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 11 ^ 3 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_cut
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea_ge) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 5186555094741517497 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      have hm : 5186555094741517497 ≤ 3 * 7 ^ 11 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea := by
        rw [show 5186555094741517497 = (3 * 7 ^ 11) * 11 ^ 3 * 13 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul_left _ h3)) ha
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he3_act : e3 = 1 := by rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases he3_act with rfl
  · by_cases hea_cut : 3 ≤ ea
    · exfalso
      have ha : 23 ^ 3 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_cut
      have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 22675104505109609553 * 25 * 27 * 29 ≤ n := by
        rw [hn_eq]
        have hm : 22675104505109609553 ≤ 3 * 7 ^ 11 * 11 ^ 1 * 13 ^ 4 * 23 ^ ea := by
          rw [show 22675104505109609553 = (3 * 7 ^ 11 * 11 ^ 1 * 13 ^ 4) * 23 ^ 3 by norm_num]
          exact Nat.mul_le_mul_left _ ha
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hea_act : ea = 1 := by rcases hea_or with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hea_act with rfl
    · have hw : 3 * 7 ^ 11 * 11 ^ 1 * 13 ^ 4 * 23 ^ 1 = 42864091692078657 := by norm_num
      have hs : 4 * powSum 7 11 * powSum 11 1 * powSum 13 4 * powSum 23 1 = 82226547312998400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot7_s7 hnot11_s7 hnot23_s7; rw [hw] at hn_eq
      have hlo6 : 25 ≤ p6 := hp6_lo
      have hub6 : p6 ≤ 26 := by
        by_contra hgt
        have h6 : 27 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
        have h7 : 29 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 31 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have hbig : 42864091692078657 * 27 * 29 * 31 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 42864091692078657 h6) h7) h8
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 42864091692078657) (s5 := 82226547312998400) (lo6 := 25) (ub6 := 26)
        hp6 hp7 hp8 hlo6 hub6 hp67 hp78 he6 he7 he8 (by norm_num)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot7_s7 hnot11_s7 hnot23_s7
        (fun hlo hub => ok_t11_1_1_p6 hp6 hlo hub)


lemma check_all_tuples {n w7 s7 e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (he2_big : ¬ 12 ≤ e2) (he3_big : ¬ 10 ≤ e3) (hea_big : ¬ 8 ≤ ea)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea))
    (hdef6 : 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 < 2 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7) (hnot23_s7 : ¬ 23 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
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
  have hea_ne2 : ea ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 23 2 := ⟨79, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have hea_ne5 : ea ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 23 5 := ⟨961272, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 5 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 8 ∨ e2 = 10 ∨ e2 = 11 := split_e2 he2 he2_big he2_ne9
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  have hea_or : ea = 1 ∨ ea = 3 ∨ ea = 4 ∨ ea = 6 ∨ ea = 7 := split_ea hea hea_big hea_ne2 hea_ne5
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_e2_1 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_2 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_5 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_8 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_10 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7
  · exact check_e2_11 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he3_or hea_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot7_s7 hnot11_s7 hnot23_s7

/- ## Section 5: `CovBad BAD39039` lifting from `3003` across `7^(e2-1)`, `11^(e3-1)`, `13^(e4-1)`, `23^ea`, `p6^e6`, `p7^e7` -/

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

lemma coprime_w5_gt_pa {q : ℕ} (e2 e3 ea : ℕ) (hq : q.Prime) (hqpa : 23 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea) q :=
  Nat.Coprime.mul_left (coprime_3003e_gt13 e2 e3 4 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq hqpa)

lemma covBad_of_w7 {n e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    : ∃ U7, CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7) U7 ∧
      77 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w4 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1) * 2342
  have he4_1 : 1 ≤ 4 := by omega
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_3003 e2 e3 4 he2 he3 he4_1
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) 4)
  have hU4_ge : 5145374 ≤ U4 := by
    have h7p : 1 ≤ 7 ^ (e2 - 1) := pow_pos (by decide : 0 < 7) (e2 - 1)
    have h11p : 1 ≤ 11 ^ (e3 - 1) := pow_pos (by decide : 0 < 11) (e3 - 1)
    have h13p : 13 ^ 3 ≤ 13 ^ (4 - 1) := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have h1 : 1 * 1 * 13 ^ 3 * 2342 ≤ U4 :=
      Nat.mul_le_mul_right 2342 (Nat.mul_le_mul (Nat.mul_le_mul h7p h11p) h13p)
    have h2 : 5145374 = 1 * 1 * 13 ^ 3 * 2342 := by norm_num
    rw [h2]; exact h1
  have hrat4 : 77 * w4 ≤ 100 * U4 := by
    have hbase : 77 * 3003 ≤ 100 * 2342 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1) * 3003 = w4 := by
      have h7 : 7 ^ (e2 - 1) * 7 ^ 1 = 7 ^ e2 := by rw [← pow_add, Nat.sub_add_cancel he2]
      have h11 : 11 ^ (e3 - 1) * 11 ^ 1 = 11 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      have h13 : 13 ^ (4 - 1) * 13 ^ 1 = 13 ^ 4 := by rw [← pow_add, Nat.sub_add_cancel he4_1]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1) * 3003
          = 3 * (7 ^ (e2 - 1) * 7 ^ 1) * (11 ^ (e3 - 1) * 11 ^ 1) * (13 ^ (4 - 1) * 13 ^ 1) := by ring
        _ = w4 := by rw [h7, h11, h13]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1) * (77 * 3003) = 77 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (4 - 1) * (100 * 2342) = 100 * U4 by dsimp only [U4]; ring]
  have hpa_pr : Nat.Prime 23 := by norm_num
  have hcov5 := covBad_lift_new_prime_pow hpa_pr hw4_pos
    (coprime_3003e_gt13 e2 e3 4 hpa_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 23 + 30 ≤ U4) ea
  set w5 := w4 * 23 ^ ea
  set U5 := 23 ^ ea * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) ea)
  have hap : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 23
  have hU5_ge : 118343602 ≤ U5 := by
    have h2 : 118343602 = 23 * 5145374 := by norm_num
    rw [h2]; exact Nat.mul_le_mul hap hU4_ge
  have hrat5 : 77 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (23 ^ ea) hrat4
    linarith only [h1, show 23 ^ ea * (77 * w4) = 77 * w5 by dsimp [w5]; ring,
      show 23 ^ ea * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hw5_ge : 151744593 ≤ w5 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ^ 4 ≤ 13 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have h1 : 3 * 7 * 11 * 13 ^ 4 * 23 ≤ w5 := by
      dsimp only [w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p) h4p) hap
    have h2 : 151744593 = 3 * 7 * 11 * 13 ^ 4 * 23 := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pa e2 e3 ea hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 18800 := by
    by_contra hge
    have hge' : 18800 ≤ p6 := not_lt.mp hge
    have h1 : 18800 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 18800 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 18800 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 151744593 * 18800 * 18800 * 18800 ≤ n := by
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
  have hw6_ge : 3793614825 ≤ w6 := by
    have h1 : 151744593 * 25 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 3793614825 = 151744593 * 25 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 514000 := by
    by_contra hge
    have hge' : 514000 ≤ p7 := not_lt.mp hge
    have h1 : 514000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 514000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 3793614825 * 514000 * 514000 ≤ n := by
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

/- ## Section 6: Main assembly for `39039_13p4_23_r3` -/

lemma main_factored {n e2 e3 ea p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (hea : 1 ≤ ea)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 25 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he2_big : 12 ≤ e2
  · exfalso
    have h2 : 7 ^ 12 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 ^ 12 * 11 * 13 ^ 4 * 23 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he3_big : 10 ≤ e3
  · exfalso
    have h2 : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3 : 11 ^ 10 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have ha : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 23
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 ^ 10 * 13 ^ 4 * 23 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases hea_big : 8 ≤ ea
  · exfalso
    have h2 : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have ha : 23 ^ 8 ≤ 23 ^ ea := Nat.pow_le_pow_right (by decide : 0 < 23) hea_big
    have h6 : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 29 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 * 7 * 11 * 13 ^ 4 * 23 ^ 8 * 25 * 27 * 29 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (13 ^ 4) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3)) ha) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4 * 23 ^ ea
  set s5 := 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 4 * powSum 23 ea
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) 4)) (pow_pos (by decide) ea)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_pa e2 e3 ea hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 ea hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_pa e2 e3 ea hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hpa_pr : Nat.Prime 23 := by norm_num
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime 3 (7 ^ e2) := ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3) (13 ^ 4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 4
    have hc4 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ 4) (23 ^ ea) :=
      (coprime_3003e_gt13 e2 e3 4 hpa_pr (by norm_num)).pow_right ea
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
  have h23_w7 : 23 ∣ w7 := by
    have hd : 23 ∣ 23 ^ ea := dvd_pow_self 23 (Nat.ne_of_gt hea)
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
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea he2_big he3_big hea_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h7_w7 (by norm_num))
      (hnot_dvd h11_w7 (by norm_num))
      (hnot_dvd h23_w7 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he2 he3 hea hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 102427600275 ≤ w7 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ^ 4 ≤ 13 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega)
    have hap : 23 ≤ 23 ^ ea := Nat.le_self_pow (Nat.ne_of_gt hea) 23
    have h6p : 25 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 27 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 * 7 * 11 * 13 ^ 4 * 23 * 25 * 27 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p) h4p) hap) h6p) h7p
    have h2 : 102427600275 = 3 * 7 * 11 * 13 ^ 4 * 23 * 25 * 27 := by norm_num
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
    have hnot23_sn := hnot_sn h23_w7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he3 hea he2_big he3_big hea_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot23_sn (dvd_mul_of_dvd_left h _))
    have hs7_30 : 30 < s7 := by
      have h7_ge : 8 ≤ powSum 7 e2 := le_trans (by decide : 8 ≤ powSum 7 1) (powSum_mono_right (by decide) he2)
      have hpos : 1 ≤ powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e3) (powSum_pos 13 4))
          (powSum_pos 23 ea)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 4 * powSum 7 e2 * (powSum 11 e3 * powSum 13 4 * powSum 23 ea * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      have hge32 : 32 ≤ 4 * powSum 7 e2 := by omega
      have hge : 32 * 1 ≤ s7 := by rw [hmul]; exact Nat.mul_le_mul hge32 hpos
      omega
    have hkill8 : hasKill39039 (powSum p8 e8) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot23_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_30 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, _, hx4e⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  dsimp only at hx2_le hx3_le hx5_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  have he4 : x4.2 = 4 := (hx4e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ 4 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
        he1, he4]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx2_le hx3_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox3003_13p4_23_r3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H4_R1.H2 :=
  OMA.OddWeirdBox3003_13p4_23_r3.main
