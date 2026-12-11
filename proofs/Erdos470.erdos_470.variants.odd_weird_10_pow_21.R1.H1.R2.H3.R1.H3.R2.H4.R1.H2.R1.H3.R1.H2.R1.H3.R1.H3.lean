import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3`

Proves `closes [(3, 4, false), (7, 1, true), (17, 2, true), (19, 1, false), (23, 1, false)] 83 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `3213 = 3^3 * 7 * 17`:** `BAD3213 = [2, 5, 6, 14, 15, 23]` (`H = 23`, `step = 2`,
   `U = 2523`, `78 * 3213 ≤ 100 * 2523`), lifted across `17^1` (`54621`, `U = 42891`), across `3^(e3 - 3)`
   (`checkModCover 54621 3 8 [1, 7]`), and unconditionally across `19^e4`, `23^e5`, `p6^e6`, `p7^e7`.
2. **Unified `d7 ≥ 8` and `E ∉ {2, 6, 14}` checker:** A single `has3`-tracked `decide +kernel` certificate
   across the 11 surviving `(e3, e4, e5)` triples first proves `8 ≤ 2 * w7 - s7` (since
   `2 * w7 - s7 ≤ 7`, `4 ∣ s7`, and `Odd w7` force `2 * w7 - s7 ∈ {2, 6}`, hence
   `9, 17, 19, 23 ∤ s7`), which yields `4 * p8 < w7` and `3 * p8 + 23 ≤ U7`, lifting `CovBad BAD3213`
   cleanly across `p8^e8`.
3. **Final elimination:** `4 ∣ 2456 ∣ sigma 1 n` and `Odd n` force `E % 4 = 2`, leaving `E ∈ {2, 6, 14}`
   from `BAD3213`; reusing the same checker eliminates all three excess values.
-/

namespace OMA.OddWeirdBox3213_23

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

/- ## Section 3: `CovBad` base `3213 = 3^3 * 7 * 17` and lifting across `17^1 * 3^(e3 - 3)` -/

def BAD3213 : List ℕ := [2, 5, 6, 14, 15, 23]

lemma ok_props_bad3213 : checkBadProps BAD3213 23 2 = true := by decide
lemma bad_le_3213 : ∀ b ∈ BAD3213, b ≤ 23 := (checkBadProps_sound ok_props_bad3213).1
lemma bad_run_3213 : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BAD3213 := (checkBadProps_sound ok_props_bad3213).2

lemma ok_cov_3213 :
    checkCovBad BAD3213 23 3213 112 [1, 3, 7, 9, 17, 21, 27, 51] [63, 119, 153, 189, 357, 459, 1071] = true := by
  decide +kernel

lemma ok_mod_3213_17 : checkModCover 3213 17 41 [1, 3, 7, 9, 21] = true := by decide +kernel
lemma ok_mod_54621_3 : checkModCover 54621 3 8 [1, 7] = true := by decide +kernel

lemma covBad_base_54621 : CovBad BAD3213 54621 42891 := by
  have h0 : CovBad BAD3213 3213 2523 := by
    have h := covBad_of_check ok_cov_3213
    have hu : 112 + ([63, 119, 153, 189, 357, 459, 1071] : List ℕ).sum = 2523 := by decide
    rwa [hu] at h
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 17) (by omega : 0 < 3213)
    h0 bad_le_3213 ok_mod_3213_17 (by omega : 17 * (23 + 1) + 41 ≤ 2523 + 1) 1
  rw [show 3213 * 17 ^ 1 = 54621 by norm_num, show 17 ^ 1 * 2523 = 42891 by norm_num] at h1
  exact h1

lemma covBad_lift_54621_e3 (e3 : ℕ) (he3 : 3 ≤ e3) :
    CovBad BAD3213 (3 ^ e3 * 7 * 17 ^ 2) (3 ^ (e3 - 3) * 42891) := by
  have h := covBad_lift_same_prime_pow_of_chk Nat.prime_three (by omega : 0 < 54621)
    covBad_base_54621 bad_le_3213 ok_mod_54621_3 (by omega : 3 * (23 + 1) + 8 ≤ 42891 + 1) (e3 - 3)
  have hm : 54621 * 3 ^ (e3 - 3) = 3 ^ e3 * 7 * 17 ^ 2 := by
    have hpow : 3 ^ 3 * 3 ^ (e3 - 3) = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    calc 54621 * 3 ^ (e3 - 3) = (3 ^ 3 * 3 ^ (e3 - 3)) * 7 * 17 ^ 2 := by ring
      _ = 3 ^ e3 * 7 * 17 ^ 2 := by rw [hpow]
  rwa [hm] at h

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 8` and `E ∉ {2, 6, 14}` (`has3`-tracked) -/

def hasSmallFactor79 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0 || Nat.beq (p % 47) 0 || Nat.beq (p % 53) 0 ||
  Nat.beq (p % 59) 0 || Nat.beq (p % 61) 0 || Nat.beq (p % 67) 0 || Nat.beq (p % 71) 0 ||
  Nat.beq (p % 73) 0 || Nat.beq (p % 79) 0

def checkE8Pow (has3 : Bool) (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      let E := s7 * s8p - 2 * w7 * pe8
      if has3 then
        Nat.beq (s8p % 3) 0 || !Nat.beq E 6
      else
        !Nat.beq E 2 && !Nat.beq E 6 && !Nat.beq E 14
    else
      checkE8Pow has3 w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) (needDiv3 : Bool) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      (if needDiv3 then !Nat.beq ((q + 1) % 3) 0 else Nat.beq ((q + 1) % 3) 0)

def checkW7 (has3 : Bool) (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 7 then false
    else
      let ok1 :=
        if has3 then
          checkE8One w7 s7 p7 d7 6 false
        else
          checkE8One w7 s7 p7 d7 2 false &&
          checkE8One w7 s7 p7 d7 6 true &&
          checkE8One w7 s7 p7 d7 14 false
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow has3 w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (has3 : Bool) (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let d3 := Nat.beq (s7p % 3) 0
      let d9 := Nat.beq (s7p % 9) 0
      let okCur :=
        if d9 || (has3 && d3) then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 (has3 || d3) p7 w7 s7
      okCur && checkP7Pow has3 w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (has3 : Bool) (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
     hasSmallFactor79 p7 then true
  else checkP7Pow has3 w6 s6 p7 4 p7 (p7 + 1)

def checkB7Loop (has3 : Bool) (w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 has3 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop has3 w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (has3 : Bool) (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let a := p6 + 2
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble a b then b else a
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop has3 w6 s6 lo7 ub7 145 b7_0

def checkP6Pow (has3 : Bool) (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let d3 := Nat.beq (s6p % 3) 0
      let d9 := Nat.beq (s6p % 9) 0
      let okCur :=
        if d9 || (has3 && d3) then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 (has3 || d3) w6 s6 p6
      okCur && checkP6Pow has3 w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (has3 : Bool) (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
     hasSmallFactor79 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow has3 w5 s5 p6 6 p6 (p6 + 1)

def checkBoxB6 (has3 : Bool) (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 has3 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness lemmas for the `has3`-tracked checker -/

lemma hasSmallFactor79_false_of_prime {p : ℕ} (hp : p.Prime) (h79 : 79 < p) :
    hasSmallFactor79 p = false := by
  have hnd : ∀ q : ℕ, q.Prime → q ≤ 79 → Nat.beq (p % q) 0 = false := fun q hq hq79 =>
    beq_false (fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega)
  simp only [hasSmallFactor79,
    hnd 11 (by decide) (by decide), hnd 13 (by decide) (by decide), hnd 17 (by decide) (by decide),
    hnd 19 (by decide) (by decide), hnd 23 (by decide) (by decide), hnd 29 (by decide) (by decide),
    hnd 31 (by decide) (by decide), hnd 37 (by decide) (by decide), hnd 41 (by decide) (by decide),
    hnd 43 (by decide) (by decide), hnd 47 (by decide) (by decide), hnd 53 (by decide) (by decide),
    hnd 59 (by decide) (by decide), hnd 61 (by decide) (by decide), hnd 67 (by decide) (by decide),
    hnd 71 (by decide) (by decide), hnd 73 (by decide) (by decide), hnd 79 (by decide) (by decide),
    Bool.or_false]

lemma beq_mod3_mul (a b : ℕ) :
    Nat.beq ((a * b) % 3) 0 = (Nat.beq (a % 3) 0 || Nat.beq (b % 3) 0) := by
  by_cases ha : a % 3 = 0 <;> by_cases hb : b % 3 = 0
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha, hb]
    simp [ha, hb, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha]; simp
    simp [ha, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, hb]; simp
    simp [hb, h]
  · have h : (a * b) % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a * b := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp hd with h1 | h2
      · exact ha (Nat.mod_eq_zero_of_dvd h1)
      · exact hb (Nat.mod_eq_zero_of_dvd h2)
    simp [beq_false ha, beq_false hb, beq_false h]

lemma checkW7_d7_ge8 {has3 : Bool} {p7 w7 s7 : ℕ}
    (hdef7 : s7 < 2 * w7) (hchk : checkW7 has3 p7 w7 s7 = true) :
    8 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w7 - s7 ≤ 7 := by omega
  have hble : Nat.ble (2 * w7 - s7) 7 = true := Nat.ble_eq.mpr hle
  rw [hble] at hchk; exact Bool.false_ne_true hchk

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow has3 w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    (has3 = true → powSum q e8 % 3 ≠ 0 ∧ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 → False) ∧
    (has3 = false →
      (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 14) → False)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, has3, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hdef_prev => by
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
      rw [hmul] at h
      constructor
      · intro htrue ⟨h3, h6⟩
        rw [htrue, beq_false h3, h6] at h
        simp at h
      · intro hfalse hE
        rw [hfalse] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases hE with h2 | h6 | h14
        · rw [h2] at h; exact Bool.false_ne_true h.1.1.symm
        · rw [h6] at h; exact Bool.false_ne_true h.1.2.symm
        · rw [h14] at h; exact Bool.false_ne_true h.2.symm
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow has3 w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hdef_prev

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ} {needDiv3 : Bool}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8)
    (hE_pos : 0 < E) (hs7_E : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (h3cond : if needDiv3 then (p8 + 1) % 3 = 0 else (p8 + 1) % 3 ≠ 0)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E needDiv3 = true) :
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
  have h3b : (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0) = false := by
    cases needDiv3
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3cond ⊢
      exact beq_false h3cond
    · simp only [↓reduceIte] at h3cond ⊢
      simp [h3cond]
  have hbad : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8) || Nat.beq (p8 % 2) 0 ||
      Nat.beq (p8 % 3) 0 || Nat.beq (p8 % 5) 0 || Nat.beq (p8 % 7) 0 ||
      (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0)) = false := by
    simp [ble_false hp78, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
      beq_false hns.2.2.1, beq_false hns.2.2.2, h3b]
  rw [hbad] at hchk; exact Bool.false_ne_true hchk

lemma checkW7_elim_sound {w7 s7 p7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_14 : 14 < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hdef_prev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (h3_w7 : 3 ∣ w7) (hnot9_sn : ¬ 9 ∣ s7 * powSum p8 e8)
    (hchk : checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 14) : False := by
  have hd7_8 : 8 ≤ 2 * w7 - s7 := checkW7_d7_ge8 hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 7 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd7_pos : 0 < d7 := by omega
  by_cases he8_1 : e8 = 1
  · subst he8_1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hab hnot9_sn hE
    rw [pow_one] at hlim hab hE
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      rw [hb] at hchk; simp only [↓reduceIte] at hchk
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2)
      have hE6 : s7 * (p8 + 1) - 2 * (w7 * p8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1 hE6
    · have hb : Nat.beq (s7 % 3) 0 = false := beq_false h3s
      rw [hb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have h3_2n : 3 ∣ 2 * (w7 * p8) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2
      rcases hE with hE2 | hE6 | hE14
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE2] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.1 hE2
      · have h3_p8 : (p8 + 1) % 3 = 0 := by
          have hsum : s7 * (p8 + 1) = 2 * (w7 * p8) + 6 := by omega
          have h3_sn : 3 ∣ s7 * (p8 + 1) := by rw [hsum]; exact dvd_add h3_2n ⟨2, by norm_num⟩
          rcases Nat.prime_three.dvd_mul.mp h3_sn with h1 | h2
          · exact absurd (Nat.mod_eq_zero_of_dvd h1) h3s
          · exact Nat.mod_eq_zero_of_dvd h2
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.2 hE6
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE14] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.2 hE14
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
    have hstart : checkE8Pow (Nat.beq (s7 % 3) 0) w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    have hres := checkE8Pow_sound 5 hp8.pos hstart e8 he8_2 hlim hab hdef_prev
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * powSum p8 e8 := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 _) 2)
      have hE6 : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : powSum p8 e8 % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact hres.1 hb ⟨h3_p8, hE6⟩
    · exact hres.2 (beq_false h3s) hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 p7 k : ℕ},
    1 ≤ p7 → has3 = Nat.beq (s6 % 3) 0 →
    checkP7Pow has3 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    ¬ 9 ∣ s6 * powSum p7 e7 →
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, has3, w6, s6, p7, k, hp7, hh3, h, e7, hke, hlim, hdef, hnot9 => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      have hnot_kill : ¬ (Nat.beq (powSum p7 e7 % 9) 0 || (has3 && Nat.beq (powSum p7 e7 % 3) 0)) = true := by
        intro hc
        rcases Bool.or_eq_true_iff.mp hc with h9 | h33
        · exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h9)) _)
        · rcases Bool.and_eq_true_iff.mp h33 with ⟨hc1, hc2⟩
          exact hnot9 (mul_dvd_mul (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1)))
            (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)))
      rw [if_neg hnot_kill] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP7Pow has3 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hh3 hnext e7 (by omega) hlim hdef hnot9

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop has3 w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT →
    checkP7 has3 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, has3, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_7, hlo, hub, hb7, hlim => by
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

lemma checkW6_sound {has3 : Bool} {w6 s6 p6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp7_79 : 79 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s6 % 3) 0)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hnot9 : ¬ 9 ∣ s6 * powSum p7 e7)
    (hchk : checkW6 has3 w6 s6 p6 = true) :
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  simp only [checkW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble (p6 + 2) (s6 / d6 + 1) then s6 / d6 + 1 else p6 + 2
  have hlo7 : lo7 ≤ p7 := by
    dsimp only [lo7]
    split_ifs <;> omega
  have hab2 : 2 * w6 * (p7 - 1) * (p7 + 1) < s6 * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hub7 : p7 ≤ (2 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 (by omega) hab2)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by
    have := Nat.div_mul_le_self lo7 210
    omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 145 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor79 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor79_false_of_prime hp7 hp7_79]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow has3 w6 s6 p7 4 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 4 hp7.pos hh3 hstart e7 he7 hlim7e hdef7 hnot9

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w5 s5 p6 k : ℕ},
    1 ≤ p6 → has3 = Nat.beq (s5 % 3) 0 →
    checkP6Pow has3 w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    ¬ 9 ∣ s5 * powSum p6 e6 →
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, has3, w5, s5, p6, k, hp6, hh3, h, e6, hke, hlim, hdef, hnot9 => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      have hnot_kill : ¬ (Nat.beq (powSum p6 e6 % 9) 0 || (has3 && Nat.beq (powSum p6 e6 % 3) 0)) = true := by
        intro hc
        rcases Bool.or_eq_true_iff.mp hc with h9 | h33
        · exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h9)) _)
        · rcases Bool.and_eq_true_iff.mp h33 with ⟨hc1, hc2⟩
          exact hnot9 (mul_dvd_mul (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1)))
            (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)))
      rw [if_neg hnot_kill] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP6Pow has3 w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hh3 hnext e6 (by omega) hlim hdef hnot9

lemma checkP6_sound {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_79 : 79 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6)
    (hchk : checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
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
      hasSmallFactor79 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor79_false_of_prime hp6 hp6_79]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow has3 w5 s5 p6 6 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 6 hp6.pos hh3 hstart e6 he6 hlim6e hdef6 hnot9_6

lemma get_checkW7_case {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 79 < lo6) (hs5_lt : s5 < 2 * w5) (hub_ok : (3 * s5) / (2 * w5 - s5) + 1 ≤ ub6)
    (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_7 : ¬ 9 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW7 (Nat.beq ((s5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 (by omega) hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  have hd_pos : 0 < 2 * w5 - s5 := by omega
  have hp6_ub : p6 ≤ ub6 :=
    le_trans (le_div_add_one_of_mul_lt hd_pos (d_bound_tail3 hs5_lt (by omega) hab3)) hub_ok
  have hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6 := fun h => hnot9_7 (dvd_mul_of_dvd_left h _)
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8 hh3
    hdef6 hlim hab hnot9_6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 rfl hdef6 hdef7 hlim hab hnot9_7 hchk_w6

/- ### Kernel certificates for `3213_23` (`e3 ≥ 4, p4 = 19, p5 = 23, next = 83`) -/

theorem ok_t4_1_1_0 : checkBoxB6 true 71608131 142644480 83 749 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_210 : checkBoxB6 true 71608131 142644480 83 749 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_420 : checkBoxB6 true 71608131 142644480 83 749 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_1_630 : checkBoxB6 true 71608131 142644480 83 749 630 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 749) :
    checkP6 true 71608131 142644480 83 749 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 := by omega
  rcases hq with h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_630 _ hr

theorem ok_t4_1_2_0 : checkBoxB6 false 1646987013 3286766560 83 1369 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_210 : checkBoxB6 false 1646987013 3286766560 83 1369 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_420 : checkBoxB6 false 1646987013 3286766560 83 1369 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_630 : checkBoxB6 false 1646987013 3286766560 83 1369 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_840 : checkBoxB6 false 1646987013 3286766560 83 1369 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_1050 : checkBoxB6 false 1646987013 3286766560 83 1369 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_2_1260 : checkBoxB6 false 1646987013 3286766560 83 1369 1260 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 1369) :
    checkP6 false 1646987013 3286766560 83 1369 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 := by omega
  rcases hq with h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_1260 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 true 37880701299 75601574400 83 1420 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_210 : checkBoxB6 true 37880701299 75601574400 83 1420 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_420 : checkBoxB6 true 37880701299 75601574400 83 1420 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_630 : checkBoxB6 true 37880701299 75601574400 83 1420 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_840 : checkBoxB6 true 37880701299 75601574400 83 1420 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_1050 : checkBoxB6 true 37880701299 75601574400 83 1420 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_3_1260 : checkBoxB6 true 37880701299 75601574400 83 1420 1260 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 1420) :
    checkP6 true 37880701299 75601574400 83 1420 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 := by omega
  rcases hq with h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_1260 _ hr

theorem ok_t4_1_4_0 : checkBoxB6 false 871256129877 1738842154720 83 1422 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_210 : checkBoxB6 false 871256129877 1738842154720 83 1422 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_420 : checkBoxB6 false 871256129877 1738842154720 83 1422 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_630 : checkBoxB6 false 871256129877 1738842154720 83 1422 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_840 : checkBoxB6 false 871256129877 1738842154720 83 1422 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_1050 : checkBoxB6 false 871256129877 1738842154720 83 1422 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_4_1260 : checkBoxB6 false 871256129877 1738842154720 83 1422 1260 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 1422) :
    checkP6 false 871256129877 1738842154720 83 1422 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 := by omega
  rcases hq with h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_1260 _ hr

theorem ok_t4_1_6_0 : checkBoxB6 false 460894492704933 919847642491360 83 1422 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_210 : checkBoxB6 false 460894492704933 919847642491360 83 1422 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_420 : checkBoxB6 false 460894492704933 919847642491360 83 1422 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_630 : checkBoxB6 false 460894492704933 919847642491360 83 1422 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_840 : checkBoxB6 false 460894492704933 919847642491360 83 1422 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_1050 : checkBoxB6 false 460894492704933 919847642491360 83 1422 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_1_6_1260 : checkBoxB6 false 460894492704933 919847642491360 83 1422 1260 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 1422) :
    checkP6 false 460894492704933 919847642491360 83 1422 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 := by omega
  rcases hq with h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_1260 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 true 25850535291 51637301760 83 2430 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_210 : checkBoxB6 true 25850535291 51637301760 83 2430 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_420 : checkBoxB6 true 25850535291 51637301760 83 2430 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_630 : checkBoxB6 true 25850535291 51637301760 83 2430 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_840 : checkBoxB6 true 25850535291 51637301760 83 2430 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1050 : checkBoxB6 true 25850535291 51637301760 83 2430 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1260 : checkBoxB6 true 25850535291 51637301760 83 2430 1260 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1470 : checkBoxB6 true 25850535291 51637301760 83 2430 1470 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1680 : checkBoxB6 true 25850535291 51637301760 83 2430 1680 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_1890 : checkBoxB6 true 25850535291 51637301760 83 2430 1890 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2100 : checkBoxB6 true 25850535291 51637301760 83 2430 2100 MOD210_COP = true := by decide +kernel
theorem ok_t4_3_1_2310 : checkBoxB6 true 25850535291 51637301760 83 2430 2310 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 2430) :
    checkP6 true 25850535291 51637301760 83 2430 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h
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

theorem ok_t4_4_1_0 : checkBoxB6 true 491160170529 981115865664 83 2444 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_210 : checkBoxB6 true 491160170529 981115865664 83 2444 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_420 : checkBoxB6 true 491160170529 981115865664 83 2444 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_630 : checkBoxB6 true 491160170529 981115865664 83 2444 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_840 : checkBoxB6 true 491160170529 981115865664 83 2444 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1050 : checkBoxB6 true 491160170529 981115865664 83 2444 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1260 : checkBoxB6 true 491160170529 981115865664 83 2444 1260 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1470 : checkBoxB6 true 491160170529 981115865664 83 2444 1470 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1680 : checkBoxB6 true 491160170529 981115865664 83 2444 1680 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1890 : checkBoxB6 true 491160170529 981115865664 83 2444 1890 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2100 : checkBoxB6 true 491160170529 981115865664 83 2444 2100 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_2310 : checkBoxB6 true 491160170529 981115865664 83 2444 2310 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 2444) :
    checkP6 true 491160170529 981115865664 83 2444 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h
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
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_2310 _ hr

theorem ok_t4_6_1_0 : checkBoxB6 true 177308821560969 354182970149184 83 2445 0 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_210 : checkBoxB6 true 177308821560969 354182970149184 83 2445 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_420 : checkBoxB6 true 177308821560969 354182970149184 83 2445 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_630 : checkBoxB6 true 177308821560969 354182970149184 83 2445 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_840 : checkBoxB6 true 177308821560969 354182970149184 83 2445 840 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_1050 : checkBoxB6 true 177308821560969 354182970149184 83 2445 1050 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_1260 : checkBoxB6 true 177308821560969 354182970149184 83 2445 1260 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_1470 : checkBoxB6 true 177308821560969 354182970149184 83 2445 1470 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_1680 : checkBoxB6 true 177308821560969 354182970149184 83 2445 1680 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_1890 : checkBoxB6 true 177308821560969 354182970149184 83 2445 1890 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_2100 : checkBoxB6 true 177308821560969 354182970149184 83 2445 2100 MOD210_COP = true := by decide +kernel
theorem ok_t4_6_1_2310 : checkBoxB6 true 177308821560969 354182970149184 83 2445 2310 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 2445) :
    checkP6 true 177308821560969 354182970149184 83 2445 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_2310 _ hr

theorem ok_t5_1_1_0 : checkBoxB6 true 214824393 429112320 83 2400 0 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_210 : checkBoxB6 true 214824393 429112320 83 2400 210 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_420 : checkBoxB6 true 214824393 429112320 83 2400 420 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_630 : checkBoxB6 true 214824393 429112320 83 2400 630 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_840 : checkBoxB6 true 214824393 429112320 83 2400 840 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_1050 : checkBoxB6 true 214824393 429112320 83 2400 1050 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_1260 : checkBoxB6 true 214824393 429112320 83 2400 1260 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_1470 : checkBoxB6 true 214824393 429112320 83 2400 1470 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_1680 : checkBoxB6 true 214824393 429112320 83 2400 1680 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_1890 : checkBoxB6 true 214824393 429112320 83 2400 1890 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_2100 : checkBoxB6 true 214824393 429112320 83 2400 2100 MOD210_COP = true := by decide +kernel
theorem ok_t5_1_1_2310 : checkBoxB6 true 214824393 429112320 83 2400 2310 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 2400) :
    checkP6 true 214824393 429112320 83 2400 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 := by omega
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1050 _ hr
  · have hp_eq : 1260 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1260 _ hr
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_2310 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 true 644473179 1288515840 83 8979 0 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_210 : checkBoxB6 true 644473179 1288515840 83 8979 210 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_420 : checkBoxB6 true 644473179 1288515840 83 8979 420 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_630 : checkBoxB6 true 644473179 1288515840 83 8979 630 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_840 : checkBoxB6 true 644473179 1288515840 83 8979 840 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_1050 : checkBoxB6 true 644473179 1288515840 83 8979 1050 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_1260 : checkBoxB6 true 644473179 1288515840 83 8979 1260 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_1470 : checkBoxB6 true 644473179 1288515840 83 8979 1470 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_1680 : checkBoxB6 true 644473179 1288515840 83 8979 1680 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_1890 : checkBoxB6 true 644473179 1288515840 83 8979 1890 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_2100 : checkBoxB6 true 644473179 1288515840 83 8979 2100 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_2310 : checkBoxB6 true 644473179 1288515840 83 8979 2310 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_2520 : checkBoxB6 true 644473179 1288515840 83 8979 2520 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_2730 : checkBoxB6 true 644473179 1288515840 83 8979 2730 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_2940 : checkBoxB6 true 644473179 1288515840 83 8979 2940 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_3150 : checkBoxB6 true 644473179 1288515840 83 8979 3150 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_3360 : checkBoxB6 true 644473179 1288515840 83 8979 3360 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_3570 : checkBoxB6 true 644473179 1288515840 83 8979 3570 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_3780 : checkBoxB6 true 644473179 1288515840 83 8979 3780 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_3990 : checkBoxB6 true 644473179 1288515840 83 8979 3990 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_4200 : checkBoxB6 true 644473179 1288515840 83 8979 4200 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_4410 : checkBoxB6 true 644473179 1288515840 83 8979 4410 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_4620 : checkBoxB6 true 644473179 1288515840 83 8979 4620 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_4830 : checkBoxB6 true 644473179 1288515840 83 8979 4830 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_5040 : checkBoxB6 true 644473179 1288515840 83 8979 5040 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_5250 : checkBoxB6 true 644473179 1288515840 83 8979 5250 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_5460 : checkBoxB6 true 644473179 1288515840 83 8979 5460 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_5670 : checkBoxB6 true 644473179 1288515840 83 8979 5670 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_5880 : checkBoxB6 true 644473179 1288515840 83 8979 5880 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_6090 : checkBoxB6 true 644473179 1288515840 83 8979 6090 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_6300 : checkBoxB6 true 644473179 1288515840 83 8979 6300 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_6510 : checkBoxB6 true 644473179 1288515840 83 8979 6510 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_6720 : checkBoxB6 true 644473179 1288515840 83 8979 6720 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_6930 : checkBoxB6 true 644473179 1288515840 83 8979 6930 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_7140 : checkBoxB6 true 644473179 1288515840 83 8979 7140 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_7350 : checkBoxB6 true 644473179 1288515840 83 8979 7350 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_7560 : checkBoxB6 true 644473179 1288515840 83 8979 7560 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_7770 : checkBoxB6 true 644473179 1288515840 83 8979 7770 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_7980 : checkBoxB6 true 644473179 1288515840 83 8979 7980 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_8190 : checkBoxB6 true 644473179 1288515840 83 8979 8190 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_8400 : checkBoxB6 true 644473179 1288515840 83 8979 8400 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_8610 : checkBoxB6 true 644473179 1288515840 83 8979 8610 MOD210_COP = true := by decide +kernel
theorem ok_t6_1_1_8820 : checkBoxB6 true 644473179 1288515840 83 8979 8820 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 8979) :
    checkP6 true 644473179 1288515840 83 8979 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 21
  · by_cases hlt1 : p6 / 210 < 10
    · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 0 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr
      · have hp_eq : 210 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_210 _ hr
      · have hp_eq : 420 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_420 _ hr
      · have hp_eq : 630 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_630 _ hr
      · have hp_eq : 840 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_840 _ hr
      · have hp_eq : 1050 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1050 _ hr
      · have hp_eq : 1260 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1260 _ hr
      · have hp_eq : 1470 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1470 _ hr
      · have hp_eq : 1680 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1680 _ hr
      · have hp_eq : 1890 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_1890 _ hr
    · have hq : p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 ∨ p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 ∨ p6 / 210 = 20 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 2100 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_2100 _ hr
      · have hp_eq : 2310 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_2310 _ hr
      · have hp_eq : 2520 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_2520 _ hr
      · have hp_eq : 2730 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_2730 _ hr
      · have hp_eq : 2940 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_2940 _ hr
      · have hp_eq : 3150 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3150 _ hr
      · have hp_eq : 3360 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3360 _ hr
      · have hp_eq : 3570 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3570 _ hr
      · have hp_eq : 3780 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3780 _ hr
      · have hp_eq : 3990 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_3990 _ hr
      · have hp_eq : 4200 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_4200 _ hr
  · by_cases hlt1 : p6 / 210 < 32
    · have hq : p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 ∨ p6 / 210 = 27 ∨ p6 / 210 = 28 ∨ p6 / 210 = 29 ∨ p6 / 210 = 30 ∨ p6 / 210 = 31 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 4410 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_4410 _ hr
      · have hp_eq : 4620 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_4620 _ hr
      · have hp_eq : 4830 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_4830 _ hr
      · have hp_eq : 5040 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_5040 _ hr
      · have hp_eq : 5250 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_5250 _ hr
      · have hp_eq : 5460 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_5460 _ hr
      · have hp_eq : 5670 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_5670 _ hr
      · have hp_eq : 5880 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_5880 _ hr
      · have hp_eq : 6090 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_6090 _ hr
      · have hp_eq : 6300 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_6300 _ hr
      · have hp_eq : 6510 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_6510 _ hr
    · have hq : p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 ∨ p6 / 210 = 37 ∨ p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 := by omega
      rcases hq with h|h|h|h|h|h|h|h|h|h|h
      · have hp_eq : 6720 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_6720 _ hr
      · have hp_eq : 6930 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_6930 _ hr
      · have hp_eq : 7140 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_7140 _ hr
      · have hp_eq : 7350 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_7350 _ hr
      · have hp_eq : 7560 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_7560 _ hr
      · have hp_eq : 7770 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_7770 _ hr
      · have hp_eq : 7980 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_7980 _ hr
      · have hp_eq : 8190 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_8190 _ hr
      · have hp_eq : 8400 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_8400 _ hr
      · have hp_eq : 8610 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_8610 _ hr
      · have hp_eq : 8820 + p6 % 210 = p6 := by omega
        rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_8820 _ hr

theorem ok_t7_1_1_0 : checkBoxB6 true 1933419537 3866726400 83 102954 0 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_210 : checkBoxB6 true 1933419537 3866726400 83 102954 210 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_420 : checkBoxB6 true 1933419537 3866726400 83 102954 420 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_630 : checkBoxB6 true 1933419537 3866726400 83 102954 630 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_840 : checkBoxB6 true 1933419537 3866726400 83 102954 840 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_1050 : checkBoxB6 true 1933419537 3866726400 83 102954 1050 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_1260 : checkBoxB6 true 1933419537 3866726400 83 102954 1260 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_1470 : checkBoxB6 true 1933419537 3866726400 83 102954 1470 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_1680 : checkBoxB6 true 1933419537 3866726400 83 102954 1680 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_1890 : checkBoxB6 true 1933419537 3866726400 83 102954 1890 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_2100 : checkBoxB6 true 1933419537 3866726400 83 102954 2100 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_2310 : checkBoxB6 true 1933419537 3866726400 83 102954 2310 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_2520 : checkBoxB6 true 1933419537 3866726400 83 102954 2520 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_2730 : checkBoxB6 true 1933419537 3866726400 83 102954 2730 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_2940 : checkBoxB6 true 1933419537 3866726400 83 102954 2940 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_3150 : checkBoxB6 true 1933419537 3866726400 83 102954 3150 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_3360 : checkBoxB6 true 1933419537 3866726400 83 102954 3360 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_3570 : checkBoxB6 true 1933419537 3866726400 83 102954 3570 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_3780 : checkBoxB6 true 1933419537 3866726400 83 102954 3780 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_3990 : checkBoxB6 true 1933419537 3866726400 83 102954 3990 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_4200 : checkBoxB6 true 1933419537 3866726400 83 102954 4200 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_4410 : checkBoxB6 true 1933419537 3866726400 83 102954 4410 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_4620 : checkBoxB6 true 1933419537 3866726400 83 102954 4620 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_4830 : checkBoxB6 true 1933419537 3866726400 83 102954 4830 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_5040 : checkBoxB6 true 1933419537 3866726400 83 102954 5040 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_5250 : checkBoxB6 true 1933419537 3866726400 83 102954 5250 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_5460 : checkBoxB6 true 1933419537 3866726400 83 102954 5460 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_5670 : checkBoxB6 true 1933419537 3866726400 83 102954 5670 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_5880 : checkBoxB6 true 1933419537 3866726400 83 102954 5880 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_6090 : checkBoxB6 true 1933419537 3866726400 83 102954 6090 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_6300 : checkBoxB6 true 1933419537 3866726400 83 102954 6300 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_6510 : checkBoxB6 true 1933419537 3866726400 83 102954 6510 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_6720 : checkBoxB6 true 1933419537 3866726400 83 102954 6720 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_6930 : checkBoxB6 true 1933419537 3866726400 83 102954 6930 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_7140 : checkBoxB6 true 1933419537 3866726400 83 102954 7140 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_7350 : checkBoxB6 true 1933419537 3866726400 83 102954 7350 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_7560 : checkBoxB6 true 1933419537 3866726400 83 102954 7560 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_7770 : checkBoxB6 true 1933419537 3866726400 83 102954 7770 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_7980 : checkBoxB6 true 1933419537 3866726400 83 102954 7980 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_8190 : checkBoxB6 true 1933419537 3866726400 83 102954 8190 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_8400 : checkBoxB6 true 1933419537 3866726400 83 102954 8400 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_8610 : checkBoxB6 true 1933419537 3866726400 83 102954 8610 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_8820 : checkBoxB6 true 1933419537 3866726400 83 102954 8820 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_9030 : checkBoxB6 true 1933419537 3866726400 83 102954 9030 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_9240 : checkBoxB6 true 1933419537 3866726400 83 102954 9240 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_9450 : checkBoxB6 true 1933419537 3866726400 83 102954 9450 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_9660 : checkBoxB6 true 1933419537 3866726400 83 102954 9660 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_9870 : checkBoxB6 true 1933419537 3866726400 83 102954 9870 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_10080 : checkBoxB6 true 1933419537 3866726400 83 102954 10080 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_10290 : checkBoxB6 true 1933419537 3866726400 83 102954 10290 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_10500 : checkBoxB6 true 1933419537 3866726400 83 102954 10500 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_10710 : checkBoxB6 true 1933419537 3866726400 83 102954 10710 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_10920 : checkBoxB6 true 1933419537 3866726400 83 102954 10920 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_11130 : checkBoxB6 true 1933419537 3866726400 83 102954 11130 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_11340 : checkBoxB6 true 1933419537 3866726400 83 102954 11340 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_11550 : checkBoxB6 true 1933419537 3866726400 83 102954 11550 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_11760 : checkBoxB6 true 1933419537 3866726400 83 102954 11760 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_11970 : checkBoxB6 true 1933419537 3866726400 83 102954 11970 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_12180 : checkBoxB6 true 1933419537 3866726400 83 102954 12180 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_12390 : checkBoxB6 true 1933419537 3866726400 83 102954 12390 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_12600 : checkBoxB6 true 1933419537 3866726400 83 102954 12600 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_12810 : checkBoxB6 true 1933419537 3866726400 83 102954 12810 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_13020 : checkBoxB6 true 1933419537 3866726400 83 102954 13020 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_13230 : checkBoxB6 true 1933419537 3866726400 83 102954 13230 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_13440 : checkBoxB6 true 1933419537 3866726400 83 102954 13440 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_13650 : checkBoxB6 true 1933419537 3866726400 83 102954 13650 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_13860 : checkBoxB6 true 1933419537 3866726400 83 102954 13860 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_14070 : checkBoxB6 true 1933419537 3866726400 83 102954 14070 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_14280 : checkBoxB6 true 1933419537 3866726400 83 102954 14280 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_14490 : checkBoxB6 true 1933419537 3866726400 83 102954 14490 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_14700 : checkBoxB6 true 1933419537 3866726400 83 102954 14700 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_14910 : checkBoxB6 true 1933419537 3866726400 83 102954 14910 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_15120 : checkBoxB6 true 1933419537 3866726400 83 102954 15120 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_15330 : checkBoxB6 true 1933419537 3866726400 83 102954 15330 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_15540 : checkBoxB6 true 1933419537 3866726400 83 102954 15540 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_15750 : checkBoxB6 true 1933419537 3866726400 83 102954 15750 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_15960 : checkBoxB6 true 1933419537 3866726400 83 102954 15960 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_16170 : checkBoxB6 true 1933419537 3866726400 83 102954 16170 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_16380 : checkBoxB6 true 1933419537 3866726400 83 102954 16380 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_16590 : checkBoxB6 true 1933419537 3866726400 83 102954 16590 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_16800 : checkBoxB6 true 1933419537 3866726400 83 102954 16800 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_17010 : checkBoxB6 true 1933419537 3866726400 83 102954 17010 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_17220 : checkBoxB6 true 1933419537 3866726400 83 102954 17220 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_17430 : checkBoxB6 true 1933419537 3866726400 83 102954 17430 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_17640 : checkBoxB6 true 1933419537 3866726400 83 102954 17640 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_17850 : checkBoxB6 true 1933419537 3866726400 83 102954 17850 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_18060 : checkBoxB6 true 1933419537 3866726400 83 102954 18060 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_18270 : checkBoxB6 true 1933419537 3866726400 83 102954 18270 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_18480 : checkBoxB6 true 1933419537 3866726400 83 102954 18480 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_18690 : checkBoxB6 true 1933419537 3866726400 83 102954 18690 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_18900 : checkBoxB6 true 1933419537 3866726400 83 102954 18900 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_19110 : checkBoxB6 true 1933419537 3866726400 83 102954 19110 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_19320 : checkBoxB6 true 1933419537 3866726400 83 102954 19320 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_19530 : checkBoxB6 true 1933419537 3866726400 83 102954 19530 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_19740 : checkBoxB6 true 1933419537 3866726400 83 102954 19740 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_19950 : checkBoxB6 true 1933419537 3866726400 83 102954 19950 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_20160 : checkBoxB6 true 1933419537 3866726400 83 102954 20160 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_20370 : checkBoxB6 true 1933419537 3866726400 83 102954 20370 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_20580 : checkBoxB6 true 1933419537 3866726400 83 102954 20580 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_20790 : checkBoxB6 true 1933419537 3866726400 83 102954 20790 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_21000 : checkBoxB6 true 1933419537 3866726400 83 102954 21000 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_21210 : checkBoxB6 true 1933419537 3866726400 83 102954 21210 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_21420 : checkBoxB6 true 1933419537 3866726400 83 102954 21420 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_21630 : checkBoxB6 true 1933419537 3866726400 83 102954 21630 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_21840 : checkBoxB6 true 1933419537 3866726400 83 102954 21840 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_22050 : checkBoxB6 true 1933419537 3866726400 83 102954 22050 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_22260 : checkBoxB6 true 1933419537 3866726400 83 102954 22260 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_22470 : checkBoxB6 true 1933419537 3866726400 83 102954 22470 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_22680 : checkBoxB6 true 1933419537 3866726400 83 102954 22680 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_22890 : checkBoxB6 true 1933419537 3866726400 83 102954 22890 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_23100 : checkBoxB6 true 1933419537 3866726400 83 102954 23100 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_23310 : checkBoxB6 true 1933419537 3866726400 83 102954 23310 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_23520 : checkBoxB6 true 1933419537 3866726400 83 102954 23520 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_23730 : checkBoxB6 true 1933419537 3866726400 83 102954 23730 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_23940 : checkBoxB6 true 1933419537 3866726400 83 102954 23940 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_24150 : checkBoxB6 true 1933419537 3866726400 83 102954 24150 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_24360 : checkBoxB6 true 1933419537 3866726400 83 102954 24360 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_24570 : checkBoxB6 true 1933419537 3866726400 83 102954 24570 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_24780 : checkBoxB6 true 1933419537 3866726400 83 102954 24780 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_24990 : checkBoxB6 true 1933419537 3866726400 83 102954 24990 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_25200 : checkBoxB6 true 1933419537 3866726400 83 102954 25200 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_25410 : checkBoxB6 true 1933419537 3866726400 83 102954 25410 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_25620 : checkBoxB6 true 1933419537 3866726400 83 102954 25620 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_25830 : checkBoxB6 true 1933419537 3866726400 83 102954 25830 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_26040 : checkBoxB6 true 1933419537 3866726400 83 102954 26040 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_26250 : checkBoxB6 true 1933419537 3866726400 83 102954 26250 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_26460 : checkBoxB6 true 1933419537 3866726400 83 102954 26460 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_26670 : checkBoxB6 true 1933419537 3866726400 83 102954 26670 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_26880 : checkBoxB6 true 1933419537 3866726400 83 102954 26880 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_27090 : checkBoxB6 true 1933419537 3866726400 83 102954 27090 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_27300 : checkBoxB6 true 1933419537 3866726400 83 102954 27300 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_27510 : checkBoxB6 true 1933419537 3866726400 83 102954 27510 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_27720 : checkBoxB6 true 1933419537 3866726400 83 102954 27720 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_27930 : checkBoxB6 true 1933419537 3866726400 83 102954 27930 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_28140 : checkBoxB6 true 1933419537 3866726400 83 102954 28140 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_28350 : checkBoxB6 true 1933419537 3866726400 83 102954 28350 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_28560 : checkBoxB6 true 1933419537 3866726400 83 102954 28560 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_28770 : checkBoxB6 true 1933419537 3866726400 83 102954 28770 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_28980 : checkBoxB6 true 1933419537 3866726400 83 102954 28980 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_29190 : checkBoxB6 true 1933419537 3866726400 83 102954 29190 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_29400 : checkBoxB6 true 1933419537 3866726400 83 102954 29400 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_29610 : checkBoxB6 true 1933419537 3866726400 83 102954 29610 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_29820 : checkBoxB6 true 1933419537 3866726400 83 102954 29820 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_30030 : checkBoxB6 true 1933419537 3866726400 83 102954 30030 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_30240 : checkBoxB6 true 1933419537 3866726400 83 102954 30240 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_30450 : checkBoxB6 true 1933419537 3866726400 83 102954 30450 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_30660 : checkBoxB6 true 1933419537 3866726400 83 102954 30660 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_30870 : checkBoxB6 true 1933419537 3866726400 83 102954 30870 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_31080 : checkBoxB6 true 1933419537 3866726400 83 102954 31080 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_31290 : checkBoxB6 true 1933419537 3866726400 83 102954 31290 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_31500 : checkBoxB6 true 1933419537 3866726400 83 102954 31500 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_31710 : checkBoxB6 true 1933419537 3866726400 83 102954 31710 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_31920 : checkBoxB6 true 1933419537 3866726400 83 102954 31920 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_32130 : checkBoxB6 true 1933419537 3866726400 83 102954 32130 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_32340 : checkBoxB6 true 1933419537 3866726400 83 102954 32340 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_32550 : checkBoxB6 true 1933419537 3866726400 83 102954 32550 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_32760 : checkBoxB6 true 1933419537 3866726400 83 102954 32760 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_32970 : checkBoxB6 true 1933419537 3866726400 83 102954 32970 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_33180 : checkBoxB6 true 1933419537 3866726400 83 102954 33180 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_33390 : checkBoxB6 true 1933419537 3866726400 83 102954 33390 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_33600 : checkBoxB6 true 1933419537 3866726400 83 102954 33600 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_33810 : checkBoxB6 true 1933419537 3866726400 83 102954 33810 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_34020 : checkBoxB6 true 1933419537 3866726400 83 102954 34020 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_34230 : checkBoxB6 true 1933419537 3866726400 83 102954 34230 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_34440 : checkBoxB6 true 1933419537 3866726400 83 102954 34440 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_34650 : checkBoxB6 true 1933419537 3866726400 83 102954 34650 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_34860 : checkBoxB6 true 1933419537 3866726400 83 102954 34860 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_35070 : checkBoxB6 true 1933419537 3866726400 83 102954 35070 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_35280 : checkBoxB6 true 1933419537 3866726400 83 102954 35280 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_35490 : checkBoxB6 true 1933419537 3866726400 83 102954 35490 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_35700 : checkBoxB6 true 1933419537 3866726400 83 102954 35700 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_35910 : checkBoxB6 true 1933419537 3866726400 83 102954 35910 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_36120 : checkBoxB6 true 1933419537 3866726400 83 102954 36120 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_36330 : checkBoxB6 true 1933419537 3866726400 83 102954 36330 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_36540 : checkBoxB6 true 1933419537 3866726400 83 102954 36540 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_36750 : checkBoxB6 true 1933419537 3866726400 83 102954 36750 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_36960 : checkBoxB6 true 1933419537 3866726400 83 102954 36960 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_37170 : checkBoxB6 true 1933419537 3866726400 83 102954 37170 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_37380 : checkBoxB6 true 1933419537 3866726400 83 102954 37380 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_37590 : checkBoxB6 true 1933419537 3866726400 83 102954 37590 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_37800 : checkBoxB6 true 1933419537 3866726400 83 102954 37800 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_38010 : checkBoxB6 true 1933419537 3866726400 83 102954 38010 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_38220 : checkBoxB6 true 1933419537 3866726400 83 102954 38220 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_38430 : checkBoxB6 true 1933419537 3866726400 83 102954 38430 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_38640 : checkBoxB6 true 1933419537 3866726400 83 102954 38640 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_38850 : checkBoxB6 true 1933419537 3866726400 83 102954 38850 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_39060 : checkBoxB6 true 1933419537 3866726400 83 102954 39060 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_39270 : checkBoxB6 true 1933419537 3866726400 83 102954 39270 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_39480 : checkBoxB6 true 1933419537 3866726400 83 102954 39480 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_39690 : checkBoxB6 true 1933419537 3866726400 83 102954 39690 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_39900 : checkBoxB6 true 1933419537 3866726400 83 102954 39900 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_40110 : checkBoxB6 true 1933419537 3866726400 83 102954 40110 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_40320 : checkBoxB6 true 1933419537 3866726400 83 102954 40320 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_40530 : checkBoxB6 true 1933419537 3866726400 83 102954 40530 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_40740 : checkBoxB6 true 1933419537 3866726400 83 102954 40740 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_40950 : checkBoxB6 true 1933419537 3866726400 83 102954 40950 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_41160 : checkBoxB6 true 1933419537 3866726400 83 102954 41160 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_41370 : checkBoxB6 true 1933419537 3866726400 83 102954 41370 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_41580 : checkBoxB6 true 1933419537 3866726400 83 102954 41580 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_41790 : checkBoxB6 true 1933419537 3866726400 83 102954 41790 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_42000 : checkBoxB6 true 1933419537 3866726400 83 102954 42000 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_42210 : checkBoxB6 true 1933419537 3866726400 83 102954 42210 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_42420 : checkBoxB6 true 1933419537 3866726400 83 102954 42420 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_42630 : checkBoxB6 true 1933419537 3866726400 83 102954 42630 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_42840 : checkBoxB6 true 1933419537 3866726400 83 102954 42840 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_43050 : checkBoxB6 true 1933419537 3866726400 83 102954 43050 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_43260 : checkBoxB6 true 1933419537 3866726400 83 102954 43260 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_43470 : checkBoxB6 true 1933419537 3866726400 83 102954 43470 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_43680 : checkBoxB6 true 1933419537 3866726400 83 102954 43680 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_43890 : checkBoxB6 true 1933419537 3866726400 83 102954 43890 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_44100 : checkBoxB6 true 1933419537 3866726400 83 102954 44100 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_44310 : checkBoxB6 true 1933419537 3866726400 83 102954 44310 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_44520 : checkBoxB6 true 1933419537 3866726400 83 102954 44520 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_44730 : checkBoxB6 true 1933419537 3866726400 83 102954 44730 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_44940 : checkBoxB6 true 1933419537 3866726400 83 102954 44940 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_45150 : checkBoxB6 true 1933419537 3866726400 83 102954 45150 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_45360 : checkBoxB6 true 1933419537 3866726400 83 102954 45360 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_45570 : checkBoxB6 true 1933419537 3866726400 83 102954 45570 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_45780 : checkBoxB6 true 1933419537 3866726400 83 102954 45780 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_45990 : checkBoxB6 true 1933419537 3866726400 83 102954 45990 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_46200 : checkBoxB6 true 1933419537 3866726400 83 102954 46200 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_46410 : checkBoxB6 true 1933419537 3866726400 83 102954 46410 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_46620 : checkBoxB6 true 1933419537 3866726400 83 102954 46620 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_46830 : checkBoxB6 true 1933419537 3866726400 83 102954 46830 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_47040 : checkBoxB6 true 1933419537 3866726400 83 102954 47040 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_47250 : checkBoxB6 true 1933419537 3866726400 83 102954 47250 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_47460 : checkBoxB6 true 1933419537 3866726400 83 102954 47460 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_47670 : checkBoxB6 true 1933419537 3866726400 83 102954 47670 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_47880 : checkBoxB6 true 1933419537 3866726400 83 102954 47880 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_48090 : checkBoxB6 true 1933419537 3866726400 83 102954 48090 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_48300 : checkBoxB6 true 1933419537 3866726400 83 102954 48300 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_48510 : checkBoxB6 true 1933419537 3866726400 83 102954 48510 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_48720 : checkBoxB6 true 1933419537 3866726400 83 102954 48720 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_48930 : checkBoxB6 true 1933419537 3866726400 83 102954 48930 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_49140 : checkBoxB6 true 1933419537 3866726400 83 102954 49140 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_49350 : checkBoxB6 true 1933419537 3866726400 83 102954 49350 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_49560 : checkBoxB6 true 1933419537 3866726400 83 102954 49560 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_49770 : checkBoxB6 true 1933419537 3866726400 83 102954 49770 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_49980 : checkBoxB6 true 1933419537 3866726400 83 102954 49980 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_50190 : checkBoxB6 true 1933419537 3866726400 83 102954 50190 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_50400 : checkBoxB6 true 1933419537 3866726400 83 102954 50400 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_50610 : checkBoxB6 true 1933419537 3866726400 83 102954 50610 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_50820 : checkBoxB6 true 1933419537 3866726400 83 102954 50820 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_51030 : checkBoxB6 true 1933419537 3866726400 83 102954 51030 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_51240 : checkBoxB6 true 1933419537 3866726400 83 102954 51240 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_51450 : checkBoxB6 true 1933419537 3866726400 83 102954 51450 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_51660 : checkBoxB6 true 1933419537 3866726400 83 102954 51660 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_51870 : checkBoxB6 true 1933419537 3866726400 83 102954 51870 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_52080 : checkBoxB6 true 1933419537 3866726400 83 102954 52080 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_52290 : checkBoxB6 true 1933419537 3866726400 83 102954 52290 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_52500 : checkBoxB6 true 1933419537 3866726400 83 102954 52500 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_52710 : checkBoxB6 true 1933419537 3866726400 83 102954 52710 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_52920 : checkBoxB6 true 1933419537 3866726400 83 102954 52920 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_53130 : checkBoxB6 true 1933419537 3866726400 83 102954 53130 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_53340 : checkBoxB6 true 1933419537 3866726400 83 102954 53340 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_53550 : checkBoxB6 true 1933419537 3866726400 83 102954 53550 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_53760 : checkBoxB6 true 1933419537 3866726400 83 102954 53760 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_53970 : checkBoxB6 true 1933419537 3866726400 83 102954 53970 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_54180 : checkBoxB6 true 1933419537 3866726400 83 102954 54180 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_54390 : checkBoxB6 true 1933419537 3866726400 83 102954 54390 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_54600 : checkBoxB6 true 1933419537 3866726400 83 102954 54600 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_54810 : checkBoxB6 true 1933419537 3866726400 83 102954 54810 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_55020 : checkBoxB6 true 1933419537 3866726400 83 102954 55020 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_55230 : checkBoxB6 true 1933419537 3866726400 83 102954 55230 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_55440 : checkBoxB6 true 1933419537 3866726400 83 102954 55440 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_55650 : checkBoxB6 true 1933419537 3866726400 83 102954 55650 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_55860 : checkBoxB6 true 1933419537 3866726400 83 102954 55860 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_56070 : checkBoxB6 true 1933419537 3866726400 83 102954 56070 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_56280 : checkBoxB6 true 1933419537 3866726400 83 102954 56280 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_56490 : checkBoxB6 true 1933419537 3866726400 83 102954 56490 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_56700 : checkBoxB6 true 1933419537 3866726400 83 102954 56700 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_56910 : checkBoxB6 true 1933419537 3866726400 83 102954 56910 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_57120 : checkBoxB6 true 1933419537 3866726400 83 102954 57120 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_57330 : checkBoxB6 true 1933419537 3866726400 83 102954 57330 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_57540 : checkBoxB6 true 1933419537 3866726400 83 102954 57540 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_57750 : checkBoxB6 true 1933419537 3866726400 83 102954 57750 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_57960 : checkBoxB6 true 1933419537 3866726400 83 102954 57960 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_58170 : checkBoxB6 true 1933419537 3866726400 83 102954 58170 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_58380 : checkBoxB6 true 1933419537 3866726400 83 102954 58380 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_58590 : checkBoxB6 true 1933419537 3866726400 83 102954 58590 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_58800 : checkBoxB6 true 1933419537 3866726400 83 102954 58800 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_59010 : checkBoxB6 true 1933419537 3866726400 83 102954 59010 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_59220 : checkBoxB6 true 1933419537 3866726400 83 102954 59220 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_59430 : checkBoxB6 true 1933419537 3866726400 83 102954 59430 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_59640 : checkBoxB6 true 1933419537 3866726400 83 102954 59640 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_59850 : checkBoxB6 true 1933419537 3866726400 83 102954 59850 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_60060 : checkBoxB6 true 1933419537 3866726400 83 102954 60060 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_60270 : checkBoxB6 true 1933419537 3866726400 83 102954 60270 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_60480 : checkBoxB6 true 1933419537 3866726400 83 102954 60480 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_60690 : checkBoxB6 true 1933419537 3866726400 83 102954 60690 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_60900 : checkBoxB6 true 1933419537 3866726400 83 102954 60900 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_61110 : checkBoxB6 true 1933419537 3866726400 83 102954 61110 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_61320 : checkBoxB6 true 1933419537 3866726400 83 102954 61320 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_61530 : checkBoxB6 true 1933419537 3866726400 83 102954 61530 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_61740 : checkBoxB6 true 1933419537 3866726400 83 102954 61740 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_61950 : checkBoxB6 true 1933419537 3866726400 83 102954 61950 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_62160 : checkBoxB6 true 1933419537 3866726400 83 102954 62160 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_62370 : checkBoxB6 true 1933419537 3866726400 83 102954 62370 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_62580 : checkBoxB6 true 1933419537 3866726400 83 102954 62580 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_62790 : checkBoxB6 true 1933419537 3866726400 83 102954 62790 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_63000 : checkBoxB6 true 1933419537 3866726400 83 102954 63000 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_63210 : checkBoxB6 true 1933419537 3866726400 83 102954 63210 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_63420 : checkBoxB6 true 1933419537 3866726400 83 102954 63420 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_63630 : checkBoxB6 true 1933419537 3866726400 83 102954 63630 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_63840 : checkBoxB6 true 1933419537 3866726400 83 102954 63840 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_64050 : checkBoxB6 true 1933419537 3866726400 83 102954 64050 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_64260 : checkBoxB6 true 1933419537 3866726400 83 102954 64260 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_64470 : checkBoxB6 true 1933419537 3866726400 83 102954 64470 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_64680 : checkBoxB6 true 1933419537 3866726400 83 102954 64680 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_64890 : checkBoxB6 true 1933419537 3866726400 83 102954 64890 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_65100 : checkBoxB6 true 1933419537 3866726400 83 102954 65100 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_65310 : checkBoxB6 true 1933419537 3866726400 83 102954 65310 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_65520 : checkBoxB6 true 1933419537 3866726400 83 102954 65520 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_65730 : checkBoxB6 true 1933419537 3866726400 83 102954 65730 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_65940 : checkBoxB6 true 1933419537 3866726400 83 102954 65940 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_66150 : checkBoxB6 true 1933419537 3866726400 83 102954 66150 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_66360 : checkBoxB6 true 1933419537 3866726400 83 102954 66360 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_66570 : checkBoxB6 true 1933419537 3866726400 83 102954 66570 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_66780 : checkBoxB6 true 1933419537 3866726400 83 102954 66780 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_66990 : checkBoxB6 true 1933419537 3866726400 83 102954 66990 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_67200 : checkBoxB6 true 1933419537 3866726400 83 102954 67200 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_67410 : checkBoxB6 true 1933419537 3866726400 83 102954 67410 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_67620 : checkBoxB6 true 1933419537 3866726400 83 102954 67620 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_67830 : checkBoxB6 true 1933419537 3866726400 83 102954 67830 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_68040 : checkBoxB6 true 1933419537 3866726400 83 102954 68040 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_68250 : checkBoxB6 true 1933419537 3866726400 83 102954 68250 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_68460 : checkBoxB6 true 1933419537 3866726400 83 102954 68460 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_68670 : checkBoxB6 true 1933419537 3866726400 83 102954 68670 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_68880 : checkBoxB6 true 1933419537 3866726400 83 102954 68880 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_69090 : checkBoxB6 true 1933419537 3866726400 83 102954 69090 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_69300 : checkBoxB6 true 1933419537 3866726400 83 102954 69300 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_69510 : checkBoxB6 true 1933419537 3866726400 83 102954 69510 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_69720 : checkBoxB6 true 1933419537 3866726400 83 102954 69720 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_69930 : checkBoxB6 true 1933419537 3866726400 83 102954 69930 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_70140 : checkBoxB6 true 1933419537 3866726400 83 102954 70140 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_70350 : checkBoxB6 true 1933419537 3866726400 83 102954 70350 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_70560 : checkBoxB6 true 1933419537 3866726400 83 102954 70560 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_70770 : checkBoxB6 true 1933419537 3866726400 83 102954 70770 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_70980 : checkBoxB6 true 1933419537 3866726400 83 102954 70980 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_71190 : checkBoxB6 true 1933419537 3866726400 83 102954 71190 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_71400 : checkBoxB6 true 1933419537 3866726400 83 102954 71400 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_71610 : checkBoxB6 true 1933419537 3866726400 83 102954 71610 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_71820 : checkBoxB6 true 1933419537 3866726400 83 102954 71820 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_72030 : checkBoxB6 true 1933419537 3866726400 83 102954 72030 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_72240 : checkBoxB6 true 1933419537 3866726400 83 102954 72240 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_72450 : checkBoxB6 true 1933419537 3866726400 83 102954 72450 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_72660 : checkBoxB6 true 1933419537 3866726400 83 102954 72660 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_72870 : checkBoxB6 true 1933419537 3866726400 83 102954 72870 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_73080 : checkBoxB6 true 1933419537 3866726400 83 102954 73080 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_73290 : checkBoxB6 true 1933419537 3866726400 83 102954 73290 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_73500 : checkBoxB6 true 1933419537 3866726400 83 102954 73500 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_73710 : checkBoxB6 true 1933419537 3866726400 83 102954 73710 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_73920 : checkBoxB6 true 1933419537 3866726400 83 102954 73920 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_74130 : checkBoxB6 true 1933419537 3866726400 83 102954 74130 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_74340 : checkBoxB6 true 1933419537 3866726400 83 102954 74340 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_74550 : checkBoxB6 true 1933419537 3866726400 83 102954 74550 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_74760 : checkBoxB6 true 1933419537 3866726400 83 102954 74760 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_74970 : checkBoxB6 true 1933419537 3866726400 83 102954 74970 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_75180 : checkBoxB6 true 1933419537 3866726400 83 102954 75180 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_75390 : checkBoxB6 true 1933419537 3866726400 83 102954 75390 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_75600 : checkBoxB6 true 1933419537 3866726400 83 102954 75600 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_75810 : checkBoxB6 true 1933419537 3866726400 83 102954 75810 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_76020 : checkBoxB6 true 1933419537 3866726400 83 102954 76020 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_76230 : checkBoxB6 true 1933419537 3866726400 83 102954 76230 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_76440 : checkBoxB6 true 1933419537 3866726400 83 102954 76440 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_76650 : checkBoxB6 true 1933419537 3866726400 83 102954 76650 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_76860 : checkBoxB6 true 1933419537 3866726400 83 102954 76860 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_77070 : checkBoxB6 true 1933419537 3866726400 83 102954 77070 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_77280 : checkBoxB6 true 1933419537 3866726400 83 102954 77280 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_77490 : checkBoxB6 true 1933419537 3866726400 83 102954 77490 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_77700 : checkBoxB6 true 1933419537 3866726400 83 102954 77700 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_77910 : checkBoxB6 true 1933419537 3866726400 83 102954 77910 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_78120 : checkBoxB6 true 1933419537 3866726400 83 102954 78120 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_78330 : checkBoxB6 true 1933419537 3866726400 83 102954 78330 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_78540 : checkBoxB6 true 1933419537 3866726400 83 102954 78540 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_78750 : checkBoxB6 true 1933419537 3866726400 83 102954 78750 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_78960 : checkBoxB6 true 1933419537 3866726400 83 102954 78960 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_79170 : checkBoxB6 true 1933419537 3866726400 83 102954 79170 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_79380 : checkBoxB6 true 1933419537 3866726400 83 102954 79380 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_79590 : checkBoxB6 true 1933419537 3866726400 83 102954 79590 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_79800 : checkBoxB6 true 1933419537 3866726400 83 102954 79800 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_80010 : checkBoxB6 true 1933419537 3866726400 83 102954 80010 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_80220 : checkBoxB6 true 1933419537 3866726400 83 102954 80220 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_80430 : checkBoxB6 true 1933419537 3866726400 83 102954 80430 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_80640 : checkBoxB6 true 1933419537 3866726400 83 102954 80640 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_80850 : checkBoxB6 true 1933419537 3866726400 83 102954 80850 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_81060 : checkBoxB6 true 1933419537 3866726400 83 102954 81060 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_81270 : checkBoxB6 true 1933419537 3866726400 83 102954 81270 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_81480 : checkBoxB6 true 1933419537 3866726400 83 102954 81480 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_81690 : checkBoxB6 true 1933419537 3866726400 83 102954 81690 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_81900 : checkBoxB6 true 1933419537 3866726400 83 102954 81900 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_82110 : checkBoxB6 true 1933419537 3866726400 83 102954 82110 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_82320 : checkBoxB6 true 1933419537 3866726400 83 102954 82320 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_82530 : checkBoxB6 true 1933419537 3866726400 83 102954 82530 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_82740 : checkBoxB6 true 1933419537 3866726400 83 102954 82740 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_82950 : checkBoxB6 true 1933419537 3866726400 83 102954 82950 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_83160 : checkBoxB6 true 1933419537 3866726400 83 102954 83160 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_83370 : checkBoxB6 true 1933419537 3866726400 83 102954 83370 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_83580 : checkBoxB6 true 1933419537 3866726400 83 102954 83580 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_83790 : checkBoxB6 true 1933419537 3866726400 83 102954 83790 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_84000 : checkBoxB6 true 1933419537 3866726400 83 102954 84000 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_84210 : checkBoxB6 true 1933419537 3866726400 83 102954 84210 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_84420 : checkBoxB6 true 1933419537 3866726400 83 102954 84420 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_84630 : checkBoxB6 true 1933419537 3866726400 83 102954 84630 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_84840 : checkBoxB6 true 1933419537 3866726400 83 102954 84840 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_85050 : checkBoxB6 true 1933419537 3866726400 83 102954 85050 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_85260 : checkBoxB6 true 1933419537 3866726400 83 102954 85260 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_85470 : checkBoxB6 true 1933419537 3866726400 83 102954 85470 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_85680 : checkBoxB6 true 1933419537 3866726400 83 102954 85680 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_85890 : checkBoxB6 true 1933419537 3866726400 83 102954 85890 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_86100 : checkBoxB6 true 1933419537 3866726400 83 102954 86100 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_86310 : checkBoxB6 true 1933419537 3866726400 83 102954 86310 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_86520 : checkBoxB6 true 1933419537 3866726400 83 102954 86520 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_86730 : checkBoxB6 true 1933419537 3866726400 83 102954 86730 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_86940 : checkBoxB6 true 1933419537 3866726400 83 102954 86940 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_87150 : checkBoxB6 true 1933419537 3866726400 83 102954 87150 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_87360 : checkBoxB6 true 1933419537 3866726400 83 102954 87360 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_87570 : checkBoxB6 true 1933419537 3866726400 83 102954 87570 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_87780 : checkBoxB6 true 1933419537 3866726400 83 102954 87780 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_87990 : checkBoxB6 true 1933419537 3866726400 83 102954 87990 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_88200 : checkBoxB6 true 1933419537 3866726400 83 102954 88200 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_88410 : checkBoxB6 true 1933419537 3866726400 83 102954 88410 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_88620 : checkBoxB6 true 1933419537 3866726400 83 102954 88620 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_88830 : checkBoxB6 true 1933419537 3866726400 83 102954 88830 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_89040 : checkBoxB6 true 1933419537 3866726400 83 102954 89040 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_89250 : checkBoxB6 true 1933419537 3866726400 83 102954 89250 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_89460 : checkBoxB6 true 1933419537 3866726400 83 102954 89460 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_89670 : checkBoxB6 true 1933419537 3866726400 83 102954 89670 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_89880 : checkBoxB6 true 1933419537 3866726400 83 102954 89880 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_90090 : checkBoxB6 true 1933419537 3866726400 83 102954 90090 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_90300 : checkBoxB6 true 1933419537 3866726400 83 102954 90300 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_90510 : checkBoxB6 true 1933419537 3866726400 83 102954 90510 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_90720 : checkBoxB6 true 1933419537 3866726400 83 102954 90720 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_90930 : checkBoxB6 true 1933419537 3866726400 83 102954 90930 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_91140 : checkBoxB6 true 1933419537 3866726400 83 102954 91140 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_91350 : checkBoxB6 true 1933419537 3866726400 83 102954 91350 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_91560 : checkBoxB6 true 1933419537 3866726400 83 102954 91560 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_91770 : checkBoxB6 true 1933419537 3866726400 83 102954 91770 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_91980 : checkBoxB6 true 1933419537 3866726400 83 102954 91980 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_92190 : checkBoxB6 true 1933419537 3866726400 83 102954 92190 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_92400 : checkBoxB6 true 1933419537 3866726400 83 102954 92400 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_92610 : checkBoxB6 true 1933419537 3866726400 83 102954 92610 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_92820 : checkBoxB6 true 1933419537 3866726400 83 102954 92820 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_93030 : checkBoxB6 true 1933419537 3866726400 83 102954 93030 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_93240 : checkBoxB6 true 1933419537 3866726400 83 102954 93240 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_93450 : checkBoxB6 true 1933419537 3866726400 83 102954 93450 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_93660 : checkBoxB6 true 1933419537 3866726400 83 102954 93660 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_93870 : checkBoxB6 true 1933419537 3866726400 83 102954 93870 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_94080 : checkBoxB6 true 1933419537 3866726400 83 102954 94080 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_94290 : checkBoxB6 true 1933419537 3866726400 83 102954 94290 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_94500 : checkBoxB6 true 1933419537 3866726400 83 102954 94500 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_94710 : checkBoxB6 true 1933419537 3866726400 83 102954 94710 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_94920 : checkBoxB6 true 1933419537 3866726400 83 102954 94920 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_95130 : checkBoxB6 true 1933419537 3866726400 83 102954 95130 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_95340 : checkBoxB6 true 1933419537 3866726400 83 102954 95340 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_95550 : checkBoxB6 true 1933419537 3866726400 83 102954 95550 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_95760 : checkBoxB6 true 1933419537 3866726400 83 102954 95760 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_95970 : checkBoxB6 true 1933419537 3866726400 83 102954 95970 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_96180 : checkBoxB6 true 1933419537 3866726400 83 102954 96180 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_96390 : checkBoxB6 true 1933419537 3866726400 83 102954 96390 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_96600 : checkBoxB6 true 1933419537 3866726400 83 102954 96600 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_96810 : checkBoxB6 true 1933419537 3866726400 83 102954 96810 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_97020 : checkBoxB6 true 1933419537 3866726400 83 102954 97020 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_97230 : checkBoxB6 true 1933419537 3866726400 83 102954 97230 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_97440 : checkBoxB6 true 1933419537 3866726400 83 102954 97440 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_97650 : checkBoxB6 true 1933419537 3866726400 83 102954 97650 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_97860 : checkBoxB6 true 1933419537 3866726400 83 102954 97860 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_98070 : checkBoxB6 true 1933419537 3866726400 83 102954 98070 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_98280 : checkBoxB6 true 1933419537 3866726400 83 102954 98280 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_98490 : checkBoxB6 true 1933419537 3866726400 83 102954 98490 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_98700 : checkBoxB6 true 1933419537 3866726400 83 102954 98700 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_98910 : checkBoxB6 true 1933419537 3866726400 83 102954 98910 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_99120 : checkBoxB6 true 1933419537 3866726400 83 102954 99120 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_99330 : checkBoxB6 true 1933419537 3866726400 83 102954 99330 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_99540 : checkBoxB6 true 1933419537 3866726400 83 102954 99540 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_99750 : checkBoxB6 true 1933419537 3866726400 83 102954 99750 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_99960 : checkBoxB6 true 1933419537 3866726400 83 102954 99960 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_100170 : checkBoxB6 true 1933419537 3866726400 83 102954 100170 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_100380 : checkBoxB6 true 1933419537 3866726400 83 102954 100380 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_100590 : checkBoxB6 true 1933419537 3866726400 83 102954 100590 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_100800 : checkBoxB6 true 1933419537 3866726400 83 102954 100800 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_101010 : checkBoxB6 true 1933419537 3866726400 83 102954 101010 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_101220 : checkBoxB6 true 1933419537 3866726400 83 102954 101220 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_101430 : checkBoxB6 true 1933419537 3866726400 83 102954 101430 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_101640 : checkBoxB6 true 1933419537 3866726400 83 102954 101640 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_101850 : checkBoxB6 true 1933419537 3866726400 83 102954 101850 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_102060 : checkBoxB6 true 1933419537 3866726400 83 102954 102060 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_102270 : checkBoxB6 true 1933419537 3866726400 83 102954 102270 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_102480 : checkBoxB6 true 1933419537 3866726400 83 102954 102480 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_102690 : checkBoxB6 true 1933419537 3866726400 83 102954 102690 MOD210_COP = true := by decide +kernel
theorem ok_t7_1_1_102900 : checkBoxB6 true 1933419537 3866726400 83 102954 102900 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 83 ≤ p6) (hub : p6 ≤ 102954) :
    checkP6 true 1933419537 3866726400 83 102954 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  by_cases hlt0 : p6 / 210 < 245
  · by_cases hlt1 : p6 / 210 < 122
    · by_cases hlt2 : p6 / 210 < 61
      · by_cases hlt3 : p6 / 210 < 30
        · by_cases hlt4 : p6 / 210 < 15
          · have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 ∨ p6 / 210 = 6 ∨ p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 0 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_0 _ hr
            · have hp_eq : 210 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_210 _ hr
            · have hp_eq : 420 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_420 _ hr
            · have hp_eq : 630 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_630 _ hr
            · have hp_eq : 840 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_840 _ hr
            · have hp_eq : 1050 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1050 _ hr
            · have hp_eq : 1260 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1260 _ hr
            · have hp_eq : 1470 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1470 _ hr
            · have hp_eq : 1680 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1680 _ hr
            · have hp_eq : 1890 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_1890 _ hr
            · have hp_eq : 2100 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_2100 _ hr
            · have hp_eq : 2310 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_2310 _ hr
            · have hp_eq : 2520 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_2520 _ hr
            · have hp_eq : 2730 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_2730 _ hr
            · have hp_eq : 2940 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_2940 _ hr
          · have hq : p6 / 210 = 15 ∨ p6 / 210 = 16 ∨ p6 / 210 = 17 ∨ p6 / 210 = 18 ∨ p6 / 210 = 19 ∨ p6 / 210 = 20 ∨ p6 / 210 = 21 ∨ p6 / 210 = 22 ∨ p6 / 210 = 23 ∨ p6 / 210 = 24 ∨ p6 / 210 = 25 ∨ p6 / 210 = 26 ∨ p6 / 210 = 27 ∨ p6 / 210 = 28 ∨ p6 / 210 = 29 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 3150 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3150 _ hr
            · have hp_eq : 3360 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3360 _ hr
            · have hp_eq : 3570 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3570 _ hr
            · have hp_eq : 3780 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3780 _ hr
            · have hp_eq : 3990 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_3990 _ hr
            · have hp_eq : 4200 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_4200 _ hr
            · have hp_eq : 4410 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_4410 _ hr
            · have hp_eq : 4620 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_4620 _ hr
            · have hp_eq : 4830 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_4830 _ hr
            · have hp_eq : 5040 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_5040 _ hr
            · have hp_eq : 5250 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_5250 _ hr
            · have hp_eq : 5460 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_5460 _ hr
            · have hp_eq : 5670 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_5670 _ hr
            · have hp_eq : 5880 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_5880 _ hr
            · have hp_eq : 6090 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_6090 _ hr
        · by_cases hlt4 : p6 / 210 < 45
          · have hq : p6 / 210 = 30 ∨ p6 / 210 = 31 ∨ p6 / 210 = 32 ∨ p6 / 210 = 33 ∨ p6 / 210 = 34 ∨ p6 / 210 = 35 ∨ p6 / 210 = 36 ∨ p6 / 210 = 37 ∨ p6 / 210 = 38 ∨ p6 / 210 = 39 ∨ p6 / 210 = 40 ∨ p6 / 210 = 41 ∨ p6 / 210 = 42 ∨ p6 / 210 = 43 ∨ p6 / 210 = 44 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 6300 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_6300 _ hr
            · have hp_eq : 6510 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_6510 _ hr
            · have hp_eq : 6720 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_6720 _ hr
            · have hp_eq : 6930 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_6930 _ hr
            · have hp_eq : 7140 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_7140 _ hr
            · have hp_eq : 7350 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_7350 _ hr
            · have hp_eq : 7560 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_7560 _ hr
            · have hp_eq : 7770 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_7770 _ hr
            · have hp_eq : 7980 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_7980 _ hr
            · have hp_eq : 8190 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_8190 _ hr
            · have hp_eq : 8400 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_8400 _ hr
            · have hp_eq : 8610 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_8610 _ hr
            · have hp_eq : 8820 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_8820 _ hr
            · have hp_eq : 9030 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_9030 _ hr
            · have hp_eq : 9240 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_9240 _ hr
          · have hq : p6 / 210 = 45 ∨ p6 / 210 = 46 ∨ p6 / 210 = 47 ∨ p6 / 210 = 48 ∨ p6 / 210 = 49 ∨ p6 / 210 = 50 ∨ p6 / 210 = 51 ∨ p6 / 210 = 52 ∨ p6 / 210 = 53 ∨ p6 / 210 = 54 ∨ p6 / 210 = 55 ∨ p6 / 210 = 56 ∨ p6 / 210 = 57 ∨ p6 / 210 = 58 ∨ p6 / 210 = 59 ∨ p6 / 210 = 60 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 9450 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_9450 _ hr
            · have hp_eq : 9660 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_9660 _ hr
            · have hp_eq : 9870 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_9870 _ hr
            · have hp_eq : 10080 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_10080 _ hr
            · have hp_eq : 10290 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_10290 _ hr
            · have hp_eq : 10500 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_10500 _ hr
            · have hp_eq : 10710 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_10710 _ hr
            · have hp_eq : 10920 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_10920 _ hr
            · have hp_eq : 11130 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_11130 _ hr
            · have hp_eq : 11340 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_11340 _ hr
            · have hp_eq : 11550 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_11550 _ hr
            · have hp_eq : 11760 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_11760 _ hr
            · have hp_eq : 11970 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_11970 _ hr
            · have hp_eq : 12180 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_12180 _ hr
            · have hp_eq : 12390 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_12390 _ hr
            · have hp_eq : 12600 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_12600 _ hr
      · by_cases hlt3 : p6 / 210 < 91
        · by_cases hlt4 : p6 / 210 < 76
          · have hq : p6 / 210 = 61 ∨ p6 / 210 = 62 ∨ p6 / 210 = 63 ∨ p6 / 210 = 64 ∨ p6 / 210 = 65 ∨ p6 / 210 = 66 ∨ p6 / 210 = 67 ∨ p6 / 210 = 68 ∨ p6 / 210 = 69 ∨ p6 / 210 = 70 ∨ p6 / 210 = 71 ∨ p6 / 210 = 72 ∨ p6 / 210 = 73 ∨ p6 / 210 = 74 ∨ p6 / 210 = 75 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 12810 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_12810 _ hr
            · have hp_eq : 13020 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_13020 _ hr
            · have hp_eq : 13230 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_13230 _ hr
            · have hp_eq : 13440 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_13440 _ hr
            · have hp_eq : 13650 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_13650 _ hr
            · have hp_eq : 13860 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_13860 _ hr
            · have hp_eq : 14070 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_14070 _ hr
            · have hp_eq : 14280 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_14280 _ hr
            · have hp_eq : 14490 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_14490 _ hr
            · have hp_eq : 14700 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_14700 _ hr
            · have hp_eq : 14910 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_14910 _ hr
            · have hp_eq : 15120 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_15120 _ hr
            · have hp_eq : 15330 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_15330 _ hr
            · have hp_eq : 15540 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_15540 _ hr
            · have hp_eq : 15750 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_15750 _ hr
          · have hq : p6 / 210 = 76 ∨ p6 / 210 = 77 ∨ p6 / 210 = 78 ∨ p6 / 210 = 79 ∨ p6 / 210 = 80 ∨ p6 / 210 = 81 ∨ p6 / 210 = 82 ∨ p6 / 210 = 83 ∨ p6 / 210 = 84 ∨ p6 / 210 = 85 ∨ p6 / 210 = 86 ∨ p6 / 210 = 87 ∨ p6 / 210 = 88 ∨ p6 / 210 = 89 ∨ p6 / 210 = 90 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 15960 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_15960 _ hr
            · have hp_eq : 16170 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_16170 _ hr
            · have hp_eq : 16380 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_16380 _ hr
            · have hp_eq : 16590 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_16590 _ hr
            · have hp_eq : 16800 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_16800 _ hr
            · have hp_eq : 17010 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_17010 _ hr
            · have hp_eq : 17220 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_17220 _ hr
            · have hp_eq : 17430 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_17430 _ hr
            · have hp_eq : 17640 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_17640 _ hr
            · have hp_eq : 17850 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_17850 _ hr
            · have hp_eq : 18060 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_18060 _ hr
            · have hp_eq : 18270 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_18270 _ hr
            · have hp_eq : 18480 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_18480 _ hr
            · have hp_eq : 18690 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_18690 _ hr
            · have hp_eq : 18900 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_18900 _ hr
        · by_cases hlt4 : p6 / 210 < 106
          · have hq : p6 / 210 = 91 ∨ p6 / 210 = 92 ∨ p6 / 210 = 93 ∨ p6 / 210 = 94 ∨ p6 / 210 = 95 ∨ p6 / 210 = 96 ∨ p6 / 210 = 97 ∨ p6 / 210 = 98 ∨ p6 / 210 = 99 ∨ p6 / 210 = 100 ∨ p6 / 210 = 101 ∨ p6 / 210 = 102 ∨ p6 / 210 = 103 ∨ p6 / 210 = 104 ∨ p6 / 210 = 105 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 19110 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_19110 _ hr
            · have hp_eq : 19320 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_19320 _ hr
            · have hp_eq : 19530 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_19530 _ hr
            · have hp_eq : 19740 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_19740 _ hr
            · have hp_eq : 19950 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_19950 _ hr
            · have hp_eq : 20160 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_20160 _ hr
            · have hp_eq : 20370 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_20370 _ hr
            · have hp_eq : 20580 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_20580 _ hr
            · have hp_eq : 20790 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_20790 _ hr
            · have hp_eq : 21000 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_21000 _ hr
            · have hp_eq : 21210 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_21210 _ hr
            · have hp_eq : 21420 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_21420 _ hr
            · have hp_eq : 21630 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_21630 _ hr
            · have hp_eq : 21840 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_21840 _ hr
            · have hp_eq : 22050 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_22050 _ hr
          · have hq : p6 / 210 = 106 ∨ p6 / 210 = 107 ∨ p6 / 210 = 108 ∨ p6 / 210 = 109 ∨ p6 / 210 = 110 ∨ p6 / 210 = 111 ∨ p6 / 210 = 112 ∨ p6 / 210 = 113 ∨ p6 / 210 = 114 ∨ p6 / 210 = 115 ∨ p6 / 210 = 116 ∨ p6 / 210 = 117 ∨ p6 / 210 = 118 ∨ p6 / 210 = 119 ∨ p6 / 210 = 120 ∨ p6 / 210 = 121 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 22260 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_22260 _ hr
            · have hp_eq : 22470 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_22470 _ hr
            · have hp_eq : 22680 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_22680 _ hr
            · have hp_eq : 22890 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_22890 _ hr
            · have hp_eq : 23100 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_23100 _ hr
            · have hp_eq : 23310 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_23310 _ hr
            · have hp_eq : 23520 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_23520 _ hr
            · have hp_eq : 23730 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_23730 _ hr
            · have hp_eq : 23940 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_23940 _ hr
            · have hp_eq : 24150 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_24150 _ hr
            · have hp_eq : 24360 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_24360 _ hr
            · have hp_eq : 24570 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_24570 _ hr
            · have hp_eq : 24780 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_24780 _ hr
            · have hp_eq : 24990 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_24990 _ hr
            · have hp_eq : 25200 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_25200 _ hr
            · have hp_eq : 25410 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_25410 _ hr
    · by_cases hlt2 : p6 / 210 < 183
      · by_cases hlt3 : p6 / 210 < 152
        · by_cases hlt4 : p6 / 210 < 137
          · have hq : p6 / 210 = 122 ∨ p6 / 210 = 123 ∨ p6 / 210 = 124 ∨ p6 / 210 = 125 ∨ p6 / 210 = 126 ∨ p6 / 210 = 127 ∨ p6 / 210 = 128 ∨ p6 / 210 = 129 ∨ p6 / 210 = 130 ∨ p6 / 210 = 131 ∨ p6 / 210 = 132 ∨ p6 / 210 = 133 ∨ p6 / 210 = 134 ∨ p6 / 210 = 135 ∨ p6 / 210 = 136 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 25620 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_25620 _ hr
            · have hp_eq : 25830 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_25830 _ hr
            · have hp_eq : 26040 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_26040 _ hr
            · have hp_eq : 26250 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_26250 _ hr
            · have hp_eq : 26460 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_26460 _ hr
            · have hp_eq : 26670 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_26670 _ hr
            · have hp_eq : 26880 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_26880 _ hr
            · have hp_eq : 27090 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_27090 _ hr
            · have hp_eq : 27300 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_27300 _ hr
            · have hp_eq : 27510 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_27510 _ hr
            · have hp_eq : 27720 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_27720 _ hr
            · have hp_eq : 27930 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_27930 _ hr
            · have hp_eq : 28140 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_28140 _ hr
            · have hp_eq : 28350 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_28350 _ hr
            · have hp_eq : 28560 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_28560 _ hr
          · have hq : p6 / 210 = 137 ∨ p6 / 210 = 138 ∨ p6 / 210 = 139 ∨ p6 / 210 = 140 ∨ p6 / 210 = 141 ∨ p6 / 210 = 142 ∨ p6 / 210 = 143 ∨ p6 / 210 = 144 ∨ p6 / 210 = 145 ∨ p6 / 210 = 146 ∨ p6 / 210 = 147 ∨ p6 / 210 = 148 ∨ p6 / 210 = 149 ∨ p6 / 210 = 150 ∨ p6 / 210 = 151 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 28770 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_28770 _ hr
            · have hp_eq : 28980 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_28980 _ hr
            · have hp_eq : 29190 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_29190 _ hr
            · have hp_eq : 29400 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_29400 _ hr
            · have hp_eq : 29610 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_29610 _ hr
            · have hp_eq : 29820 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_29820 _ hr
            · have hp_eq : 30030 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_30030 _ hr
            · have hp_eq : 30240 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_30240 _ hr
            · have hp_eq : 30450 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_30450 _ hr
            · have hp_eq : 30660 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_30660 _ hr
            · have hp_eq : 30870 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_30870 _ hr
            · have hp_eq : 31080 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_31080 _ hr
            · have hp_eq : 31290 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_31290 _ hr
            · have hp_eq : 31500 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_31500 _ hr
            · have hp_eq : 31710 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_31710 _ hr
        · by_cases hlt4 : p6 / 210 < 167
          · have hq : p6 / 210 = 152 ∨ p6 / 210 = 153 ∨ p6 / 210 = 154 ∨ p6 / 210 = 155 ∨ p6 / 210 = 156 ∨ p6 / 210 = 157 ∨ p6 / 210 = 158 ∨ p6 / 210 = 159 ∨ p6 / 210 = 160 ∨ p6 / 210 = 161 ∨ p6 / 210 = 162 ∨ p6 / 210 = 163 ∨ p6 / 210 = 164 ∨ p6 / 210 = 165 ∨ p6 / 210 = 166 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 31920 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_31920 _ hr
            · have hp_eq : 32130 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_32130 _ hr
            · have hp_eq : 32340 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_32340 _ hr
            · have hp_eq : 32550 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_32550 _ hr
            · have hp_eq : 32760 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_32760 _ hr
            · have hp_eq : 32970 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_32970 _ hr
            · have hp_eq : 33180 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_33180 _ hr
            · have hp_eq : 33390 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_33390 _ hr
            · have hp_eq : 33600 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_33600 _ hr
            · have hp_eq : 33810 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_33810 _ hr
            · have hp_eq : 34020 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_34020 _ hr
            · have hp_eq : 34230 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_34230 _ hr
            · have hp_eq : 34440 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_34440 _ hr
            · have hp_eq : 34650 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_34650 _ hr
            · have hp_eq : 34860 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_34860 _ hr
          · have hq : p6 / 210 = 167 ∨ p6 / 210 = 168 ∨ p6 / 210 = 169 ∨ p6 / 210 = 170 ∨ p6 / 210 = 171 ∨ p6 / 210 = 172 ∨ p6 / 210 = 173 ∨ p6 / 210 = 174 ∨ p6 / 210 = 175 ∨ p6 / 210 = 176 ∨ p6 / 210 = 177 ∨ p6 / 210 = 178 ∨ p6 / 210 = 179 ∨ p6 / 210 = 180 ∨ p6 / 210 = 181 ∨ p6 / 210 = 182 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 35070 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_35070 _ hr
            · have hp_eq : 35280 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_35280 _ hr
            · have hp_eq : 35490 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_35490 _ hr
            · have hp_eq : 35700 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_35700 _ hr
            · have hp_eq : 35910 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_35910 _ hr
            · have hp_eq : 36120 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_36120 _ hr
            · have hp_eq : 36330 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_36330 _ hr
            · have hp_eq : 36540 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_36540 _ hr
            · have hp_eq : 36750 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_36750 _ hr
            · have hp_eq : 36960 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_36960 _ hr
            · have hp_eq : 37170 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_37170 _ hr
            · have hp_eq : 37380 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_37380 _ hr
            · have hp_eq : 37590 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_37590 _ hr
            · have hp_eq : 37800 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_37800 _ hr
            · have hp_eq : 38010 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_38010 _ hr
            · have hp_eq : 38220 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_38220 _ hr
      · by_cases hlt3 : p6 / 210 < 214
        · by_cases hlt4 : p6 / 210 < 198
          · have hq : p6 / 210 = 183 ∨ p6 / 210 = 184 ∨ p6 / 210 = 185 ∨ p6 / 210 = 186 ∨ p6 / 210 = 187 ∨ p6 / 210 = 188 ∨ p6 / 210 = 189 ∨ p6 / 210 = 190 ∨ p6 / 210 = 191 ∨ p6 / 210 = 192 ∨ p6 / 210 = 193 ∨ p6 / 210 = 194 ∨ p6 / 210 = 195 ∨ p6 / 210 = 196 ∨ p6 / 210 = 197 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 38430 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_38430 _ hr
            · have hp_eq : 38640 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_38640 _ hr
            · have hp_eq : 38850 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_38850 _ hr
            · have hp_eq : 39060 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_39060 _ hr
            · have hp_eq : 39270 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_39270 _ hr
            · have hp_eq : 39480 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_39480 _ hr
            · have hp_eq : 39690 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_39690 _ hr
            · have hp_eq : 39900 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_39900 _ hr
            · have hp_eq : 40110 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_40110 _ hr
            · have hp_eq : 40320 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_40320 _ hr
            · have hp_eq : 40530 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_40530 _ hr
            · have hp_eq : 40740 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_40740 _ hr
            · have hp_eq : 40950 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_40950 _ hr
            · have hp_eq : 41160 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_41160 _ hr
            · have hp_eq : 41370 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_41370 _ hr
          · have hq : p6 / 210 = 198 ∨ p6 / 210 = 199 ∨ p6 / 210 = 200 ∨ p6 / 210 = 201 ∨ p6 / 210 = 202 ∨ p6 / 210 = 203 ∨ p6 / 210 = 204 ∨ p6 / 210 = 205 ∨ p6 / 210 = 206 ∨ p6 / 210 = 207 ∨ p6 / 210 = 208 ∨ p6 / 210 = 209 ∨ p6 / 210 = 210 ∨ p6 / 210 = 211 ∨ p6 / 210 = 212 ∨ p6 / 210 = 213 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 41580 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_41580 _ hr
            · have hp_eq : 41790 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_41790 _ hr
            · have hp_eq : 42000 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_42000 _ hr
            · have hp_eq : 42210 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_42210 _ hr
            · have hp_eq : 42420 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_42420 _ hr
            · have hp_eq : 42630 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_42630 _ hr
            · have hp_eq : 42840 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_42840 _ hr
            · have hp_eq : 43050 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_43050 _ hr
            · have hp_eq : 43260 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_43260 _ hr
            · have hp_eq : 43470 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_43470 _ hr
            · have hp_eq : 43680 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_43680 _ hr
            · have hp_eq : 43890 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_43890 _ hr
            · have hp_eq : 44100 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_44100 _ hr
            · have hp_eq : 44310 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_44310 _ hr
            · have hp_eq : 44520 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_44520 _ hr
            · have hp_eq : 44730 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_44730 _ hr
        · by_cases hlt4 : p6 / 210 < 229
          · have hq : p6 / 210 = 214 ∨ p6 / 210 = 215 ∨ p6 / 210 = 216 ∨ p6 / 210 = 217 ∨ p6 / 210 = 218 ∨ p6 / 210 = 219 ∨ p6 / 210 = 220 ∨ p6 / 210 = 221 ∨ p6 / 210 = 222 ∨ p6 / 210 = 223 ∨ p6 / 210 = 224 ∨ p6 / 210 = 225 ∨ p6 / 210 = 226 ∨ p6 / 210 = 227 ∨ p6 / 210 = 228 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 44940 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_44940 _ hr
            · have hp_eq : 45150 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_45150 _ hr
            · have hp_eq : 45360 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_45360 _ hr
            · have hp_eq : 45570 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_45570 _ hr
            · have hp_eq : 45780 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_45780 _ hr
            · have hp_eq : 45990 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_45990 _ hr
            · have hp_eq : 46200 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_46200 _ hr
            · have hp_eq : 46410 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_46410 _ hr
            · have hp_eq : 46620 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_46620 _ hr
            · have hp_eq : 46830 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_46830 _ hr
            · have hp_eq : 47040 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_47040 _ hr
            · have hp_eq : 47250 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_47250 _ hr
            · have hp_eq : 47460 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_47460 _ hr
            · have hp_eq : 47670 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_47670 _ hr
            · have hp_eq : 47880 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_47880 _ hr
          · have hq : p6 / 210 = 229 ∨ p6 / 210 = 230 ∨ p6 / 210 = 231 ∨ p6 / 210 = 232 ∨ p6 / 210 = 233 ∨ p6 / 210 = 234 ∨ p6 / 210 = 235 ∨ p6 / 210 = 236 ∨ p6 / 210 = 237 ∨ p6 / 210 = 238 ∨ p6 / 210 = 239 ∨ p6 / 210 = 240 ∨ p6 / 210 = 241 ∨ p6 / 210 = 242 ∨ p6 / 210 = 243 ∨ p6 / 210 = 244 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 48090 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_48090 _ hr
            · have hp_eq : 48300 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_48300 _ hr
            · have hp_eq : 48510 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_48510 _ hr
            · have hp_eq : 48720 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_48720 _ hr
            · have hp_eq : 48930 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_48930 _ hr
            · have hp_eq : 49140 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_49140 _ hr
            · have hp_eq : 49350 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_49350 _ hr
            · have hp_eq : 49560 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_49560 _ hr
            · have hp_eq : 49770 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_49770 _ hr
            · have hp_eq : 49980 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_49980 _ hr
            · have hp_eq : 50190 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_50190 _ hr
            · have hp_eq : 50400 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_50400 _ hr
            · have hp_eq : 50610 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_50610 _ hr
            · have hp_eq : 50820 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_50820 _ hr
            · have hp_eq : 51030 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_51030 _ hr
            · have hp_eq : 51240 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_51240 _ hr
  · by_cases hlt1 : p6 / 210 < 368
    · by_cases hlt2 : p6 / 210 < 306
      · by_cases hlt3 : p6 / 210 < 275
        · by_cases hlt4 : p6 / 210 < 260
          · have hq : p6 / 210 = 245 ∨ p6 / 210 = 246 ∨ p6 / 210 = 247 ∨ p6 / 210 = 248 ∨ p6 / 210 = 249 ∨ p6 / 210 = 250 ∨ p6 / 210 = 251 ∨ p6 / 210 = 252 ∨ p6 / 210 = 253 ∨ p6 / 210 = 254 ∨ p6 / 210 = 255 ∨ p6 / 210 = 256 ∨ p6 / 210 = 257 ∨ p6 / 210 = 258 ∨ p6 / 210 = 259 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 51450 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_51450 _ hr
            · have hp_eq : 51660 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_51660 _ hr
            · have hp_eq : 51870 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_51870 _ hr
            · have hp_eq : 52080 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_52080 _ hr
            · have hp_eq : 52290 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_52290 _ hr
            · have hp_eq : 52500 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_52500 _ hr
            · have hp_eq : 52710 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_52710 _ hr
            · have hp_eq : 52920 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_52920 _ hr
            · have hp_eq : 53130 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_53130 _ hr
            · have hp_eq : 53340 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_53340 _ hr
            · have hp_eq : 53550 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_53550 _ hr
            · have hp_eq : 53760 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_53760 _ hr
            · have hp_eq : 53970 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_53970 _ hr
            · have hp_eq : 54180 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_54180 _ hr
            · have hp_eq : 54390 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_54390 _ hr
          · have hq : p6 / 210 = 260 ∨ p6 / 210 = 261 ∨ p6 / 210 = 262 ∨ p6 / 210 = 263 ∨ p6 / 210 = 264 ∨ p6 / 210 = 265 ∨ p6 / 210 = 266 ∨ p6 / 210 = 267 ∨ p6 / 210 = 268 ∨ p6 / 210 = 269 ∨ p6 / 210 = 270 ∨ p6 / 210 = 271 ∨ p6 / 210 = 272 ∨ p6 / 210 = 273 ∨ p6 / 210 = 274 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 54600 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_54600 _ hr
            · have hp_eq : 54810 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_54810 _ hr
            · have hp_eq : 55020 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_55020 _ hr
            · have hp_eq : 55230 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_55230 _ hr
            · have hp_eq : 55440 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_55440 _ hr
            · have hp_eq : 55650 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_55650 _ hr
            · have hp_eq : 55860 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_55860 _ hr
            · have hp_eq : 56070 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_56070 _ hr
            · have hp_eq : 56280 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_56280 _ hr
            · have hp_eq : 56490 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_56490 _ hr
            · have hp_eq : 56700 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_56700 _ hr
            · have hp_eq : 56910 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_56910 _ hr
            · have hp_eq : 57120 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_57120 _ hr
            · have hp_eq : 57330 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_57330 _ hr
            · have hp_eq : 57540 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_57540 _ hr
        · by_cases hlt4 : p6 / 210 < 290
          · have hq : p6 / 210 = 275 ∨ p6 / 210 = 276 ∨ p6 / 210 = 277 ∨ p6 / 210 = 278 ∨ p6 / 210 = 279 ∨ p6 / 210 = 280 ∨ p6 / 210 = 281 ∨ p6 / 210 = 282 ∨ p6 / 210 = 283 ∨ p6 / 210 = 284 ∨ p6 / 210 = 285 ∨ p6 / 210 = 286 ∨ p6 / 210 = 287 ∨ p6 / 210 = 288 ∨ p6 / 210 = 289 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 57750 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_57750 _ hr
            · have hp_eq : 57960 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_57960 _ hr
            · have hp_eq : 58170 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_58170 _ hr
            · have hp_eq : 58380 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_58380 _ hr
            · have hp_eq : 58590 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_58590 _ hr
            · have hp_eq : 58800 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_58800 _ hr
            · have hp_eq : 59010 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_59010 _ hr
            · have hp_eq : 59220 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_59220 _ hr
            · have hp_eq : 59430 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_59430 _ hr
            · have hp_eq : 59640 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_59640 _ hr
            · have hp_eq : 59850 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_59850 _ hr
            · have hp_eq : 60060 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_60060 _ hr
            · have hp_eq : 60270 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_60270 _ hr
            · have hp_eq : 60480 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_60480 _ hr
            · have hp_eq : 60690 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_60690 _ hr
          · have hq : p6 / 210 = 290 ∨ p6 / 210 = 291 ∨ p6 / 210 = 292 ∨ p6 / 210 = 293 ∨ p6 / 210 = 294 ∨ p6 / 210 = 295 ∨ p6 / 210 = 296 ∨ p6 / 210 = 297 ∨ p6 / 210 = 298 ∨ p6 / 210 = 299 ∨ p6 / 210 = 300 ∨ p6 / 210 = 301 ∨ p6 / 210 = 302 ∨ p6 / 210 = 303 ∨ p6 / 210 = 304 ∨ p6 / 210 = 305 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 60900 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_60900 _ hr
            · have hp_eq : 61110 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_61110 _ hr
            · have hp_eq : 61320 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_61320 _ hr
            · have hp_eq : 61530 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_61530 _ hr
            · have hp_eq : 61740 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_61740 _ hr
            · have hp_eq : 61950 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_61950 _ hr
            · have hp_eq : 62160 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_62160 _ hr
            · have hp_eq : 62370 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_62370 _ hr
            · have hp_eq : 62580 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_62580 _ hr
            · have hp_eq : 62790 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_62790 _ hr
            · have hp_eq : 63000 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_63000 _ hr
            · have hp_eq : 63210 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_63210 _ hr
            · have hp_eq : 63420 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_63420 _ hr
            · have hp_eq : 63630 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_63630 _ hr
            · have hp_eq : 63840 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_63840 _ hr
            · have hp_eq : 64050 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_64050 _ hr
      · by_cases hlt3 : p6 / 210 < 337
        · by_cases hlt4 : p6 / 210 < 321
          · have hq : p6 / 210 = 306 ∨ p6 / 210 = 307 ∨ p6 / 210 = 308 ∨ p6 / 210 = 309 ∨ p6 / 210 = 310 ∨ p6 / 210 = 311 ∨ p6 / 210 = 312 ∨ p6 / 210 = 313 ∨ p6 / 210 = 314 ∨ p6 / 210 = 315 ∨ p6 / 210 = 316 ∨ p6 / 210 = 317 ∨ p6 / 210 = 318 ∨ p6 / 210 = 319 ∨ p6 / 210 = 320 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 64260 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_64260 _ hr
            · have hp_eq : 64470 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_64470 _ hr
            · have hp_eq : 64680 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_64680 _ hr
            · have hp_eq : 64890 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_64890 _ hr
            · have hp_eq : 65100 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_65100 _ hr
            · have hp_eq : 65310 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_65310 _ hr
            · have hp_eq : 65520 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_65520 _ hr
            · have hp_eq : 65730 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_65730 _ hr
            · have hp_eq : 65940 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_65940 _ hr
            · have hp_eq : 66150 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_66150 _ hr
            · have hp_eq : 66360 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_66360 _ hr
            · have hp_eq : 66570 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_66570 _ hr
            · have hp_eq : 66780 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_66780 _ hr
            · have hp_eq : 66990 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_66990 _ hr
            · have hp_eq : 67200 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_67200 _ hr
          · have hq : p6 / 210 = 321 ∨ p6 / 210 = 322 ∨ p6 / 210 = 323 ∨ p6 / 210 = 324 ∨ p6 / 210 = 325 ∨ p6 / 210 = 326 ∨ p6 / 210 = 327 ∨ p6 / 210 = 328 ∨ p6 / 210 = 329 ∨ p6 / 210 = 330 ∨ p6 / 210 = 331 ∨ p6 / 210 = 332 ∨ p6 / 210 = 333 ∨ p6 / 210 = 334 ∨ p6 / 210 = 335 ∨ p6 / 210 = 336 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 67410 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_67410 _ hr
            · have hp_eq : 67620 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_67620 _ hr
            · have hp_eq : 67830 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_67830 _ hr
            · have hp_eq : 68040 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_68040 _ hr
            · have hp_eq : 68250 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_68250 _ hr
            · have hp_eq : 68460 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_68460 _ hr
            · have hp_eq : 68670 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_68670 _ hr
            · have hp_eq : 68880 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_68880 _ hr
            · have hp_eq : 69090 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_69090 _ hr
            · have hp_eq : 69300 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_69300 _ hr
            · have hp_eq : 69510 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_69510 _ hr
            · have hp_eq : 69720 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_69720 _ hr
            · have hp_eq : 69930 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_69930 _ hr
            · have hp_eq : 70140 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_70140 _ hr
            · have hp_eq : 70350 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_70350 _ hr
            · have hp_eq : 70560 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_70560 _ hr
        · by_cases hlt4 : p6 / 210 < 352
          · have hq : p6 / 210 = 337 ∨ p6 / 210 = 338 ∨ p6 / 210 = 339 ∨ p6 / 210 = 340 ∨ p6 / 210 = 341 ∨ p6 / 210 = 342 ∨ p6 / 210 = 343 ∨ p6 / 210 = 344 ∨ p6 / 210 = 345 ∨ p6 / 210 = 346 ∨ p6 / 210 = 347 ∨ p6 / 210 = 348 ∨ p6 / 210 = 349 ∨ p6 / 210 = 350 ∨ p6 / 210 = 351 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 70770 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_70770 _ hr
            · have hp_eq : 70980 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_70980 _ hr
            · have hp_eq : 71190 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_71190 _ hr
            · have hp_eq : 71400 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_71400 _ hr
            · have hp_eq : 71610 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_71610 _ hr
            · have hp_eq : 71820 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_71820 _ hr
            · have hp_eq : 72030 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_72030 _ hr
            · have hp_eq : 72240 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_72240 _ hr
            · have hp_eq : 72450 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_72450 _ hr
            · have hp_eq : 72660 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_72660 _ hr
            · have hp_eq : 72870 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_72870 _ hr
            · have hp_eq : 73080 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_73080 _ hr
            · have hp_eq : 73290 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_73290 _ hr
            · have hp_eq : 73500 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_73500 _ hr
            · have hp_eq : 73710 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_73710 _ hr
          · have hq : p6 / 210 = 352 ∨ p6 / 210 = 353 ∨ p6 / 210 = 354 ∨ p6 / 210 = 355 ∨ p6 / 210 = 356 ∨ p6 / 210 = 357 ∨ p6 / 210 = 358 ∨ p6 / 210 = 359 ∨ p6 / 210 = 360 ∨ p6 / 210 = 361 ∨ p6 / 210 = 362 ∨ p6 / 210 = 363 ∨ p6 / 210 = 364 ∨ p6 / 210 = 365 ∨ p6 / 210 = 366 ∨ p6 / 210 = 367 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 73920 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_73920 _ hr
            · have hp_eq : 74130 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_74130 _ hr
            · have hp_eq : 74340 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_74340 _ hr
            · have hp_eq : 74550 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_74550 _ hr
            · have hp_eq : 74760 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_74760 _ hr
            · have hp_eq : 74970 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_74970 _ hr
            · have hp_eq : 75180 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_75180 _ hr
            · have hp_eq : 75390 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_75390 _ hr
            · have hp_eq : 75600 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_75600 _ hr
            · have hp_eq : 75810 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_75810 _ hr
            · have hp_eq : 76020 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_76020 _ hr
            · have hp_eq : 76230 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_76230 _ hr
            · have hp_eq : 76440 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_76440 _ hr
            · have hp_eq : 76650 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_76650 _ hr
            · have hp_eq : 76860 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_76860 _ hr
            · have hp_eq : 77070 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_77070 _ hr
    · by_cases hlt2 : p6 / 210 < 429
      · by_cases hlt3 : p6 / 210 < 398
        · by_cases hlt4 : p6 / 210 < 383
          · have hq : p6 / 210 = 368 ∨ p6 / 210 = 369 ∨ p6 / 210 = 370 ∨ p6 / 210 = 371 ∨ p6 / 210 = 372 ∨ p6 / 210 = 373 ∨ p6 / 210 = 374 ∨ p6 / 210 = 375 ∨ p6 / 210 = 376 ∨ p6 / 210 = 377 ∨ p6 / 210 = 378 ∨ p6 / 210 = 379 ∨ p6 / 210 = 380 ∨ p6 / 210 = 381 ∨ p6 / 210 = 382 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 77280 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_77280 _ hr
            · have hp_eq : 77490 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_77490 _ hr
            · have hp_eq : 77700 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_77700 _ hr
            · have hp_eq : 77910 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_77910 _ hr
            · have hp_eq : 78120 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_78120 _ hr
            · have hp_eq : 78330 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_78330 _ hr
            · have hp_eq : 78540 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_78540 _ hr
            · have hp_eq : 78750 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_78750 _ hr
            · have hp_eq : 78960 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_78960 _ hr
            · have hp_eq : 79170 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_79170 _ hr
            · have hp_eq : 79380 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_79380 _ hr
            · have hp_eq : 79590 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_79590 _ hr
            · have hp_eq : 79800 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_79800 _ hr
            · have hp_eq : 80010 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_80010 _ hr
            · have hp_eq : 80220 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_80220 _ hr
          · have hq : p6 / 210 = 383 ∨ p6 / 210 = 384 ∨ p6 / 210 = 385 ∨ p6 / 210 = 386 ∨ p6 / 210 = 387 ∨ p6 / 210 = 388 ∨ p6 / 210 = 389 ∨ p6 / 210 = 390 ∨ p6 / 210 = 391 ∨ p6 / 210 = 392 ∨ p6 / 210 = 393 ∨ p6 / 210 = 394 ∨ p6 / 210 = 395 ∨ p6 / 210 = 396 ∨ p6 / 210 = 397 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 80430 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_80430 _ hr
            · have hp_eq : 80640 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_80640 _ hr
            · have hp_eq : 80850 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_80850 _ hr
            · have hp_eq : 81060 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_81060 _ hr
            · have hp_eq : 81270 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_81270 _ hr
            · have hp_eq : 81480 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_81480 _ hr
            · have hp_eq : 81690 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_81690 _ hr
            · have hp_eq : 81900 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_81900 _ hr
            · have hp_eq : 82110 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_82110 _ hr
            · have hp_eq : 82320 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_82320 _ hr
            · have hp_eq : 82530 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_82530 _ hr
            · have hp_eq : 82740 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_82740 _ hr
            · have hp_eq : 82950 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_82950 _ hr
            · have hp_eq : 83160 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_83160 _ hr
            · have hp_eq : 83370 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_83370 _ hr
        · by_cases hlt4 : p6 / 210 < 413
          · have hq : p6 / 210 = 398 ∨ p6 / 210 = 399 ∨ p6 / 210 = 400 ∨ p6 / 210 = 401 ∨ p6 / 210 = 402 ∨ p6 / 210 = 403 ∨ p6 / 210 = 404 ∨ p6 / 210 = 405 ∨ p6 / 210 = 406 ∨ p6 / 210 = 407 ∨ p6 / 210 = 408 ∨ p6 / 210 = 409 ∨ p6 / 210 = 410 ∨ p6 / 210 = 411 ∨ p6 / 210 = 412 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 83580 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_83580 _ hr
            · have hp_eq : 83790 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_83790 _ hr
            · have hp_eq : 84000 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_84000 _ hr
            · have hp_eq : 84210 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_84210 _ hr
            · have hp_eq : 84420 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_84420 _ hr
            · have hp_eq : 84630 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_84630 _ hr
            · have hp_eq : 84840 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_84840 _ hr
            · have hp_eq : 85050 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_85050 _ hr
            · have hp_eq : 85260 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_85260 _ hr
            · have hp_eq : 85470 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_85470 _ hr
            · have hp_eq : 85680 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_85680 _ hr
            · have hp_eq : 85890 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_85890 _ hr
            · have hp_eq : 86100 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_86100 _ hr
            · have hp_eq : 86310 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_86310 _ hr
            · have hp_eq : 86520 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_86520 _ hr
          · have hq : p6 / 210 = 413 ∨ p6 / 210 = 414 ∨ p6 / 210 = 415 ∨ p6 / 210 = 416 ∨ p6 / 210 = 417 ∨ p6 / 210 = 418 ∨ p6 / 210 = 419 ∨ p6 / 210 = 420 ∨ p6 / 210 = 421 ∨ p6 / 210 = 422 ∨ p6 / 210 = 423 ∨ p6 / 210 = 424 ∨ p6 / 210 = 425 ∨ p6 / 210 = 426 ∨ p6 / 210 = 427 ∨ p6 / 210 = 428 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 86730 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_86730 _ hr
            · have hp_eq : 86940 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_86940 _ hr
            · have hp_eq : 87150 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_87150 _ hr
            · have hp_eq : 87360 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_87360 _ hr
            · have hp_eq : 87570 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_87570 _ hr
            · have hp_eq : 87780 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_87780 _ hr
            · have hp_eq : 87990 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_87990 _ hr
            · have hp_eq : 88200 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_88200 _ hr
            · have hp_eq : 88410 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_88410 _ hr
            · have hp_eq : 88620 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_88620 _ hr
            · have hp_eq : 88830 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_88830 _ hr
            · have hp_eq : 89040 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_89040 _ hr
            · have hp_eq : 89250 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_89250 _ hr
            · have hp_eq : 89460 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_89460 _ hr
            · have hp_eq : 89670 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_89670 _ hr
            · have hp_eq : 89880 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_89880 _ hr
      · by_cases hlt3 : p6 / 210 < 460
        · by_cases hlt4 : p6 / 210 < 444
          · have hq : p6 / 210 = 429 ∨ p6 / 210 = 430 ∨ p6 / 210 = 431 ∨ p6 / 210 = 432 ∨ p6 / 210 = 433 ∨ p6 / 210 = 434 ∨ p6 / 210 = 435 ∨ p6 / 210 = 436 ∨ p6 / 210 = 437 ∨ p6 / 210 = 438 ∨ p6 / 210 = 439 ∨ p6 / 210 = 440 ∨ p6 / 210 = 441 ∨ p6 / 210 = 442 ∨ p6 / 210 = 443 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 90090 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_90090 _ hr
            · have hp_eq : 90300 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_90300 _ hr
            · have hp_eq : 90510 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_90510 _ hr
            · have hp_eq : 90720 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_90720 _ hr
            · have hp_eq : 90930 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_90930 _ hr
            · have hp_eq : 91140 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_91140 _ hr
            · have hp_eq : 91350 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_91350 _ hr
            · have hp_eq : 91560 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_91560 _ hr
            · have hp_eq : 91770 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_91770 _ hr
            · have hp_eq : 91980 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_91980 _ hr
            · have hp_eq : 92190 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_92190 _ hr
            · have hp_eq : 92400 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_92400 _ hr
            · have hp_eq : 92610 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_92610 _ hr
            · have hp_eq : 92820 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_92820 _ hr
            · have hp_eq : 93030 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_93030 _ hr
          · have hq : p6 / 210 = 444 ∨ p6 / 210 = 445 ∨ p6 / 210 = 446 ∨ p6 / 210 = 447 ∨ p6 / 210 = 448 ∨ p6 / 210 = 449 ∨ p6 / 210 = 450 ∨ p6 / 210 = 451 ∨ p6 / 210 = 452 ∨ p6 / 210 = 453 ∨ p6 / 210 = 454 ∨ p6 / 210 = 455 ∨ p6 / 210 = 456 ∨ p6 / 210 = 457 ∨ p6 / 210 = 458 ∨ p6 / 210 = 459 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 93240 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_93240 _ hr
            · have hp_eq : 93450 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_93450 _ hr
            · have hp_eq : 93660 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_93660 _ hr
            · have hp_eq : 93870 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_93870 _ hr
            · have hp_eq : 94080 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_94080 _ hr
            · have hp_eq : 94290 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_94290 _ hr
            · have hp_eq : 94500 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_94500 _ hr
            · have hp_eq : 94710 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_94710 _ hr
            · have hp_eq : 94920 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_94920 _ hr
            · have hp_eq : 95130 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_95130 _ hr
            · have hp_eq : 95340 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_95340 _ hr
            · have hp_eq : 95550 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_95550 _ hr
            · have hp_eq : 95760 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_95760 _ hr
            · have hp_eq : 95970 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_95970 _ hr
            · have hp_eq : 96180 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_96180 _ hr
            · have hp_eq : 96390 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_96390 _ hr
        · by_cases hlt4 : p6 / 210 < 475
          · have hq : p6 / 210 = 460 ∨ p6 / 210 = 461 ∨ p6 / 210 = 462 ∨ p6 / 210 = 463 ∨ p6 / 210 = 464 ∨ p6 / 210 = 465 ∨ p6 / 210 = 466 ∨ p6 / 210 = 467 ∨ p6 / 210 = 468 ∨ p6 / 210 = 469 ∨ p6 / 210 = 470 ∨ p6 / 210 = 471 ∨ p6 / 210 = 472 ∨ p6 / 210 = 473 ∨ p6 / 210 = 474 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 96600 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_96600 _ hr
            · have hp_eq : 96810 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_96810 _ hr
            · have hp_eq : 97020 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_97020 _ hr
            · have hp_eq : 97230 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_97230 _ hr
            · have hp_eq : 97440 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_97440 _ hr
            · have hp_eq : 97650 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_97650 _ hr
            · have hp_eq : 97860 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_97860 _ hr
            · have hp_eq : 98070 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_98070 _ hr
            · have hp_eq : 98280 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_98280 _ hr
            · have hp_eq : 98490 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_98490 _ hr
            · have hp_eq : 98700 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_98700 _ hr
            · have hp_eq : 98910 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_98910 _ hr
            · have hp_eq : 99120 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_99120 _ hr
            · have hp_eq : 99330 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_99330 _ hr
            · have hp_eq : 99540 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_99540 _ hr
          · have hq : p6 / 210 = 475 ∨ p6 / 210 = 476 ∨ p6 / 210 = 477 ∨ p6 / 210 = 478 ∨ p6 / 210 = 479 ∨ p6 / 210 = 480 ∨ p6 / 210 = 481 ∨ p6 / 210 = 482 ∨ p6 / 210 = 483 ∨ p6 / 210 = 484 ∨ p6 / 210 = 485 ∨ p6 / 210 = 486 ∨ p6 / 210 = 487 ∨ p6 / 210 = 488 ∨ p6 / 210 = 489 ∨ p6 / 210 = 490 := by omega
            rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
            · have hp_eq : 99750 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_99750 _ hr
            · have hp_eq : 99960 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_99960 _ hr
            · have hp_eq : 100170 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_100170 _ hr
            · have hp_eq : 100380 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_100380 _ hr
            · have hp_eq : 100590 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_100590 _ hr
            · have hp_eq : 100800 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_100800 _ hr
            · have hp_eq : 101010 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_101010 _ hr
            · have hp_eq : 101220 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_101220 _ hr
            · have hp_eq : 101430 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_101430 _ hr
            · have hp_eq : 101640 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_101640 _ hr
            · have hp_eq : 101850 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_101850 _ hr
            · have hp_eq : 102060 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_102060 _ hr
            · have hp_eq : 102270 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_102270 _ hr
            · have hp_eq : 102480 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_102480 _ hr
            · have hp_eq : 102690 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_102690 _ hr
            · have hp_eq : 102900 + p6 % 210 = p6 := by omega
              rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_102900 _ hr


lemma split_e4 {e4 : ℕ} (hlo : 1 ≤ e4) (hhi : ¬ 7 ≤ e4)  :
    e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6 := by
  have hlt : e4 < 7 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | decide

lemma split_e5 {e5 : ℕ} (hlo : 1 ≤ e5) (hhi : ¬ 7 ≤ e5) (h5 : e5 ≠ 5) :
    e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := by
  have hlt : e5 < 7 := Nat.lt_of_not_le hhi
  interval_cases e5 <;> first | exact absurd rfl h5 | decide

lemma split_e3 {e3 : ℕ} (hlo : 4 ≤ e3) (hhi : ¬ 20 ≤ e3) (h10 : e3 ≠ 10) (h15 : e3 ≠ 15) (h17 : e3 ≠ 17) :
    e3 = 4 ∨ e3 = 5 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9 ∨ e3 = 11 ∨ e3 = 12 ∨ e3 = 13 ∨ e3 = 14 ∨ e3 = 16 ∨ e3 = 18 ∨ e3 = 19 := by
  have hlt : e3 < 20 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h10 | exact absurd rfl h15 | exact absurd rfl h17 | decide

lemma check_e3_4 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 4 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 71608131 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 23 1 = 142644480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 71608131) (s5 := 142644480) (lo6 := 83) (ub6 := 749)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_1_1_p6 hp6 hlo hub)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 1646987013 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 23 2 = 3286766560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 1646987013) (s5 := 3286766560) (lo6 := 83) (ub6 := 1369)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_1_2_p6 hp6 hlo hub)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 37880701299 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 23 3 = 75601574400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 37880701299) (s5 := 75601574400) (lo6 := 83) (ub6 := 1420)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_1_3_p6 hp6 hlo hub)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 871256129877 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 23 4 = 1738842154720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 871256129877) (s5 := 1738842154720) (lo6 := 83) (ub6 := 1422)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_1_4_p6 hp6 hlo hub)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 460894492704933 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 23 6 = 919847642491360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 460894492704933) (s5 := 919847642491360) (lo6 := 83) (ub6 := 1422)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_1_6_p6 hp6 hlo hub)
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 2 * powSum 23 1 := ⟨301930816, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 31292753247 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 2 * powSum 23 2 = 62612902968 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 2 * powSum 23 3 := ⟨160023332480, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 16553866467663 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 2 * powSum 23 4 = 33124943047416 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8756995361393727 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 8756995361393727 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 25850535291 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 23 1 = 51637301760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 25850535291) (s5 := 51637301760) (lo6 := 83) (ub6 := 2430)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_3_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 594562311693 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 23 2 = 1189809494720 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 13674933168939 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 23 3 = 27367769932800 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 314523462885597 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 23 4 = 629460860008640 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 166382911866480813 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 166382911866480813 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 491160170529 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 23 1 = 981115865664 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 491160170529) (s5 := 981115865664) (lo6 := 83) (ub6 := 2444)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_4_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 11296683922167 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 23 2 = 22606544738008 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 259823730209841 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 23 3 = 519991408801920 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5975945794826343 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 5975945794826343 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3161275325463135447 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 3161275325463135447 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 5 * powSum 23 1 := ⟨2071245397760, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 = 214636994521173 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 5 * powSum 23 2 = 429524514360480 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 5 * powSum 23 3 := ⟨1097760060812800, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 113542970101700517 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 4 = 113542970101700517 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 60064231183799573493 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 6 = 60064231183799573493 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 = 177308821560969 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 6 * powSum 23 1 = 354182970149184 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 177308821560969) (s5 := 354182970149184) (lo6 := 83) (ub6 := 2445)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t4_6_1_p6 hp6 hlo hub)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4078102895902287 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 2 = 4078102895902287 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 93796366605752601 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 3 = 93796366605752601 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2157316431932309823 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 4 = 2157316431932309823 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1141220392492191896367 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 6 = 1141220392492191896367 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_5 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 5 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 214824393 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 23 1 = 429112320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 214824393) (s5 := 429112320) (lo6 := 83) (ub6 := 2400)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t5_1_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 4940961039 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 23 2 = 9887463040 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 113642103897 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 23 3 = 227429529600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 2613768389631 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 23 4 = 5230897060480 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 1382683478114799 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 23 6 = 2767144974106240 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 2 * powSum 23 1 := ⟨908287744, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 93878259741 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 2 * powSum 23 2 = 188356170912 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 2 * powSum 23 3 := ⟨481392504320, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 49661599402989 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 2 * powSum 23 4 = 99648589002144 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 26270986084181181 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 26270986084181181 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 77551605873 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 23 1 = 155338659840 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 1783686935079 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 23 2 = 3579261620480 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 41024799506817 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 23 3 = 82329489715200 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 943570388656791 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 23 4 = 1893584735893760 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 499148735599442439 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 499148735599442439 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 1473480511587 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 23 1 = 2951455992576 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 33890051766501 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 23 2 = 68006465162272 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 779471190629523 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 23 3 = 1564271676065280 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17927837384479029 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 17927837384479029 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9483825976389406341 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 9483825976389406341 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 5 * powSum 23 1 := ⟨6230853923840, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 = 643910983563519 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 5 * powSum 23 2 = 1292123332456320 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 5 * powSum 23 3 := ⟨3302352579635200, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 340628910305101551 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 4 = 340628910305101551 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 180192693551398720479 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 6 = 180192693551398720479 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 = 531926464682907 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 6 * powSum 23 1 = 1065476042432256 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12234308687706861 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 2 = 12234308687706861 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 281389099817257803 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 3 = 281389099817257803 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6471949295796929469 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 4 = 6471949295796929469 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3423661177476575689101 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 6 = 3423661177476575689101 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_6 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 6 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 644473179 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 23 1 = 1288515840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 644473179) (s5 := 1288515840) (lo6 := 83) (ub6 := 8979)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t6_1_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 14822883117 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 23 2 = 29689552480 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 340926311691 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 23 3 = 682913395200 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 7841305168893 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 23 4 = 15707061777760 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4148050434344397 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 4148050434344397 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 2 * powSum 23 1 := ⟨2727358528, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 281634779223 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 2 * powSum 23 2 = 565585974744 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 2 * powSum 23 3 := ⟨1445500019840, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 148984798208967 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 2 * powSum 23 4 = 299219526866328 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 78812958252543543 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 78812958252543543 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 232654817619 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 23 1 = 466442734080 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 5351060805237 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 23 2 = 10747617997760 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 123074398520451 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 23 3 = 247214649062400 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2830711165970373 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 2830711165970373 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1497446206798327317 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 1497446206798327317 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 4420441534761 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 4 * powSum 23 1 = 8862476373312 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 101670155299503 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 4 * powSum 23 2 = 204206226435064 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2338413571888569 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 2338413571888569 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 53783512153437087 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 53783512153437087 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 28451477929168219023 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 28451477929168219023 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 5 * powSum 23 1 := ⟨18709679502080, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1931732950690557 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 = 1931732950690557 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 5 * powSum 23 3 := ⟨9916130136102400, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1021886730915304653 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 4 = 1021886730915304653 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 540578080654196161437 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 6 = 540578080654196161437 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 = 1595779394048721 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 6 * powSum 23 1 = 3199355259281472 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 36702926063120583 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 2 = 36702926063120583 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 844167299451773409 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 3 = 844167299451773409 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19415847887390788407 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 4 = 19415847887390788407 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 10270983532429727067303 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 6 = 10270983532429727067303 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_7 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 7 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 1933419537 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 23 1 = 3866726400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 1933419537) (s5 := 3866726400) (lo6 := 83) (ub6 := 102954)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t7_1_1_p6 hp6 hlo hub)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 44468649351 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 23 2 = 89095820800 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 1022778935073 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 23 3 = 2049364992000 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 23523915506679 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 23 4 = 47135555929600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12444151303033191 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 12444151303033191 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 2 * powSum 23 1 := ⟨8184570880, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 844904337669 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 2 * powSum 23 2 = 1697275386240 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 2 * powSum 23 3 := ⟨4337822566400, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 446954394626901 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 2 * powSum 23 4 = 897932340458880 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 236438874757630629 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 236438874757630629 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 697964452857 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 23 1 = 1399754956800 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 16053182415711 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 23 2 = 32252687129600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 369223195561353 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 23 3 = 741870127104000 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8492133497911119 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 8492133497911119 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4492338620394981951 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 4492338620394981951 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 13261324604283 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 4 * powSum 23 1 = 26595537515520 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 305010465898509 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 4 * powSum 23 2 = 612805510253440 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7015240715665707 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 7015240715665707 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 161350536460311261 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 161350536460311261 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 85354433787504657069 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 85354433787504657069 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 5 * powSum 23 1 := ⟨56146156236800, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5795198852071671 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 = 5795198852071671 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 5 * powSum 23 3 := ⟨29757462805504000, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3065660192745913959 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 4 = 3065660192745913959 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1621734241962588484311 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 6 = 1621734241962588484311 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4787338182146163 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 4787338182146163 ≤ 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 4787338182146163 = 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_8 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 8 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 5800258611 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 23 1 = 11601358080 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 133405948053 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 23 2 = 267314625760 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 3068336805219 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 23 3 = 6148719782400 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 70571746520037 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 23 4 = 141421038385120 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 37332453909099573 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 37332453909099573 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 2 * powSum 23 1 := ⟨24556207936, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 2534713013007 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 2 * powSum 23 2 = 5092343620728 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 2 * powSum 23 3 := ⟨13014790206080, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 1340863183880703 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 2 * powSum 23 4 = 2694070781236536 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 709316624272891887 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 709316624272891887 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 2093893358571 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 23 1 = 4199691624960 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 48159547247133 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 23 2 = 96767894525120 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 1107669586684059 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 23 3 = 2225836561228800 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 25476400493733357 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 25476400493733357 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13477015861184945853 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 13477015861184945853 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 39783973812849 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 4 * powSum 23 1 = 79794720942144 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 915031397695527 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 4 * powSum 23 2 = 1838603361708568 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 21045722146997121 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 21045722146997121 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 484051609380933783 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 484051609380933783 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 256063301362513971207 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 256063301362513971207 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 5 * powSum 23 1 := ⟨168455586440960, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17385596556215013 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 2 = 17385596556215013 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 5 * powSum 23 3 := ⟨89281460813708800, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9196980578237741877 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 4 = 9196980578237741877 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4865202725887765452933 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 6 = 4865202725887765452933 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 14362014546438489 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 14362014546438489 ≤ 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 14362014546438489 = 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_9 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 9 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 17400775833 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 23 1 = 34805253120 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 400217844159 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 23 2 = 801971040640 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 9205010415657 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 23 3 = 18446784153600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 211715239560111 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 23 4 = 424277485751680 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 111997361727298719 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 111997361727298719 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 9 * powSum 19 2 * powSum 23 1 := ⟨73671119104, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 7604139039021 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 2 * powSum 23 2 = 15277548324192 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 9 * powSum 19 2 * powSum 23 3 := ⟨39045693125120, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4022589551642109 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 4022589551642109 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2127949872818675661 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 2127949872818675661 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 6281680075713 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 3 * powSum 23 1 = 12599501629440 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 144478641741399 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 3 * powSum 23 2 = 290313516711680 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3323008760052177 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 3323008760052177 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 76429201481200071 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 76429201481200071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 40431047583554837559 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 40431047583554837559 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 119351921438547 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 4 * powSum 23 1 = 239392271222016 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2745094193086581 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 2745094193086581 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 63137166440991363 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 63137166440991363 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1452154828142801349 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 1452154828142801349 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 768189904087541913621 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 768189904087541913621 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2267686507332393 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 2267686507332393 ≤ 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 2267686507332393 = 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 43086043639315467 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 43086043639315467 ≤ 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 43086043639315467 = 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_11 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 11 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 156606982497 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 23 1 = 313251993600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 3601960597431 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 23 2 = 7217848019200 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 82845093740913 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 23 3 = 166023556608000 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1905437156040999 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 1905437156040999 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1007976255545688471 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 1007976255545688471 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 11 * powSum 19 2 * powSum 23 1 := ⟨663050053120, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 68437251351189 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 2 * powSum 23 2 = 137500004765760 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 11 * powSum 19 2 * powSum 23 3 := ⟨351416528153600, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 36203305964778981 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 36203305964778981 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19151548855368080949 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 19151548855368080949 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 56535120681417 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 3 * powSum 23 1 = 113397221683200 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 1300307775672591 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 3 * powSum 23 2 = 2612860982950400 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 29907078840469593 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 29907078840469593 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 687862813330800639 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 687862813330800639 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 363879428251993538031 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 363879428251993538031 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 = 1074167292946923 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 4 * powSum 23 1 = 2154562874580480 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 24705847737779229 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 2 = 24705847737779229 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 568234497968922267 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 3 = 568234497968922267 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13069393453285212141 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4 = 13069393453285212141 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6913709136787877222589 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 6 = 6913709136787877222589 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 20409178565991537 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 20409178565991537 ≤ 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 20409178565991537 = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 387774392753839203 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 387774392753839203 ≤ 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 387774392753839203 = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_12 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 12 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 469820947491 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 23 1 = 939757159680 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 10805881792293 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 23 2 = 21653571220960 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 248535281222739 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 23 3 = 498071294630400 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5716311468122997 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 5716311468122997 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3023928766637065413 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 3023928766637065413 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 12 * powSum 19 2 * powSum 23 1 := ⟨1989152654656, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 205311754053567 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 2 * powSum 23 2 = 412500531759288 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 12 * powSum 19 2 * powSum 23 3 := ⟨1054250906967680, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 108609917894336943 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 108609917894336943 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 57454646566104242847 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 57454646566104242847 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 169605362044251 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 3 * powSum 23 1 = 340192091804160 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3900923327017773 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 3900923327017773 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 89721236521408779 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 89721236521408779 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2063588439992401917 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 2063588439992401917 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1091638284755980614093 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 1091638284755980614093 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3222501878840769 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 3222501878840769 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 3222501878840769 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 61227535697974611 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 61227535697974611 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 61227535697974611 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1163323178261517609 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 1163323178261517609 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 1163323178261517609 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_13 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 13 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 1409462842473 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 23 1 = 2819272657920 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 32417645376879 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 23 2 = 64960740826240 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 745605843668217 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 23 3 = 1494214508697600 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17148934404368991 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 17148934404368991 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9071786299911196239 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 9071786299911196239 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 13 * powSum 19 2 * powSum 23 1 := ⟨5967460459264, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 615935262160701 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 2 * powSum 23 2 = 1237502112739872 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 13 * powSum 19 2 * powSum 23 3 := ⟨3162754043409920, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 325829753683010829 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 325829753683010829 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 172363939698312728541 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 172363939698312728541 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 508816086132753 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 3 * powSum 23 1 = 1020576702167040 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 11702769981053319 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 11702769981053319 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 269163709564226337 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 269163709564226337 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6190765319977205751 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 6190765319977205751 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3274914854267941842279 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 3274914854267941842279 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 9667505636522307 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 9667505636522307 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 9667505636522307 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 183682607093923833 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 183682607093923833 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 183682607093923833 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3489969534784552827 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 3489969534784552827 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 3489969534784552827 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_14 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 14 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 4228388527419 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 1 * powSum 23 1 = 8457819152640 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 97252936130637 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 1 * powSum 23 2 = 194882249642080 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2236817531004651 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 2236817531004651 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 51446803213106973 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 51446803213106973 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 27215358899733588717 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 27215358899733588717 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 14 * powSum 19 2 * powSum 23 1 := ⟨17902383873088, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1847805786482103 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 1847805786482103 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 14 * powSum 19 2 * powSum 23 3 := ⟨9488263452736640, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 977489261049032487 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 977489261049032487 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 517091819094938185623 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 517091819094938185623 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 = 1526448258398259 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 3 * powSum 23 1 = 3061730533255680 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 35108309943159957 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 2 = 35108309943159957 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 807491128692679011 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 3 = 807491128692679011 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18572295959931617253 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 4 = 18572295959931617253 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9824744562803825526837 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 6 = 9824744562803825526837 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 29002516909566921 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 29002516909566921 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 29002516909566921 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 551047821281771499 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 551047821281771499 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 551047821281771499 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 10469908604353658481 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 10469908604353658481 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 10469908604353658481 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_16 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 16 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 38055496746771 := by norm_num
      have hs : 2456 * powSum 3 16 * powSum 19 1 * powSum 23 1 = 76120377089280 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have hw : 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 875276425175733 := by norm_num
      have hs : 2456 * powSum 3 16 * powSum 19 1 * powSum 23 2 = 1753940355432160 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 20131357779041859 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 20131357779041859 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 463021228917962757 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 463021228917962757 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 244938230097602298453 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 244938230097602298453 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 16 * powSum 19 2 * powSum 23 1 := ⟨161121464838976, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 16630252078338927 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 = 16630252078338927 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 16 * powSum 19 2 * powSum 23 3 := ⟨85394376364657280, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8797403349441292383 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 4 = 8797403349441292383 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4653826371854443670607 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 6 = 4653826371854443670607 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 13738034325584331 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 13738034325584331 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ e5 := by
        rw [show 13738034325584331 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 261022652186102289 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 261022652186102289 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 261022652186102289 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4959430391535943491 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 4959430391535943491 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 4959430391535943491 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 94229177439182926329 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 94229177439182926329 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 94229177439182926329 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_18 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 18 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 342499470720939 := by norm_num
      have hs : 2456 * powSum 3 18 * powSum 19 1 * powSum 23 1 = 685083398519040 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7877487826581597 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 7877487826581597 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 181182220011376731 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 181182220011376731 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4167191060261664813 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 4167191060261664813 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2204444070878420686077 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 2204444070878420686077 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6507489943697841 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 6507489943697841 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ e5 := by
        rw [show 6507489943697841 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 123642308930258979 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 123642308930258979 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ e5 := by
        rw [show 123642308930258979 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2349203869674920601 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 2349203869674920601 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 2349203869674920601 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 44634873523823491419 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 44634873523823491419 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 44634873523823491419 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 848062596952646336961 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 848062596952646336961 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 848062596952646336961 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_19 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (_hp6 : p6.Prime) (_hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 19 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 1 = 1027498412162817 := by norm_num
      have hs : 2456 * powSum 3 19 * powSum 19 1 * powSum 23 1 = 2055250196736000 := by simp only [powSum]
      rw [hw, hs] at hdef5; exact absurd hdef5 (by norm_num)
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 23632463479744791 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 2 = 23632463479744791 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 543546660034130193 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 3 = 543546660034130193 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12501573180784994439 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 4 = 12501573180784994439 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6613332212635262058231 * 83 * 85 * 87 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 23 ^ 6 = 6613332212635262058231 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 19522469831093523 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 19522469831093523 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ e5 := by
        rw [show 19522469831093523 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 2 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 370926926790776937 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 370926926790776937 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ e5 := by
        rw [show 370926926790776937 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 3 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 7047611609024761803 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 7047611609024761803 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ e5 := by
        rw [show 7047611609024761803 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 4 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 133904620571470474257 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 133904620571470474257 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ e5 := by
        rw [show 133904620571470474257 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 5 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 23 ^ 1 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_ge
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 2544187790857939010883 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      have hm : 2544187790857939010883 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ e5 := by
        rw [show 2544187790857939010883 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 6 * 23 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])


lemma check_all_triples {n w7 s7 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he3 : 4 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he3_big : ¬ 20 ≤ e3) (he4_big : ¬ 7 ≤ e4) (he5_big : ¬ 7 ≤ e5)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 2456 * powSum 3 e3 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 e3 * powSum 19 e4 * powSum 23 e5 < 2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : 2456 * powSum 3 e3 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 < 2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ s7)
    (hnot17_s7 : ¬ 17 ∣ s7)
    (hnot19_s7 : ¬ 19 ∣ s7)
    (hnot23_s7 : ¬ 23 ∣ s7) :
    checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he3_ne10 : e3 ≠ 10 := by
    rintro rfl; have hq : 23 ∣ powSum 3 10 := ⟨3851, by simp only [powSum]⟩
    exact hnot23_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne15 : e3 ≠ 15 := by
    rintro rfl; have hq : 17 ∣ powSum 3 15 := ⟨1266080, by simp only [powSum]⟩
    exact hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne17 : e3 ≠ 17 := by
    rintro rfl; have hq : 19 ∣ powSum 3 17 := ⟨10195276, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he5_ne5 : e5 ≠ 5 := by
    rintro rfl; have hq : 9 ∣ powSum 23 5 := ⟨747656, by simp only [powSum]⟩
    exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6 := split_e4 he4 he4_big 
  have he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := split_e5 he5 he5_big he5_ne5
  have he3_or : e3 = 4 ∨ e3 = 5 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9 ∨ e3 = 11 ∨ e3 = 12 ∨ e3 = 13 ∨ e3 = 14 ∨ e3 = 16 ∨ e3 = 18 ∨ e3 = 19 := split_e3 he3 he3_big he3_ne10 he3_ne15 he3_ne17
  rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_e3_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_5 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_8 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_9 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_11 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_12 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_13 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_14 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_16 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_18 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e3_19 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7

/- ## Section 5: `CovBad BAD3213` lifting up to `w7` (unconditional) and then `n` (via `d7 ≥ 8`) -/

lemma coprime_3_7_17_gt17 {q : ℕ} (e3 : ℕ) (hq : q.Prime) (hq17 : 17 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt Nat.prime_three hq (by omega))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq17)

lemma coprime_w5_gt_p5 {q : ℕ} (e3 e4 e5 : ℕ) (hq : q.Prime) (hqp : 23 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_3_7_17_gt17 e3 hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hqp)

lemma covBad_of_w7 {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT)
    (he3 : 4 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD3213 (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      78 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  have he3_3 : 3 ≤ e3 := le_trans (by decide : 3 ≤ 4) he3
  set w3 := 3 ^ e3 * 7 * 17 ^ 2
  set U3 := 3 ^ (e3 - 3) * 42891
  have hcov3 : CovBad BAD3213 w3 U3 := covBad_lift_54621_e3 e3 he3_3
  have hw3_pos : 0 < w3 := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide)
  have hU3_ge : 128673 ≤ U3 := by
    have hpow : 3 ^ (4 - 3) ≤ 3 ^ (e3 - 3) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have h1 := Nat.mul_le_mul_right 42891 hpow
    have h2 : 128673 = 3 ^ (4 - 3) * 42891 := by norm_num
    rw [h2]; exact h1
  have hrat3 : 78 * w3 ≤ 100 * U3 := by
    have hbase : 78 * 54621 ≤ 100 * 42891 := by norm_num
    have h1 := Nat.mul_le_mul_left (3 ^ (e3 - 3)) hbase
    have hm : 3 ^ (e3 - 3) * 54621 = w3 := by
      have hpow : 3 ^ (e3 - 3) * 3 ^ 3 = 3 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3_3]
      calc 3 ^ (e3 - 3) * 54621 = (3 ^ (e3 - 3) * 3 ^ 3) * 7 * 17 ^ 2 := by ring
        _ = 3 ^ e3 * 7 * 17 ^ 2 := by rw [hpow]
    have hl : 3 ^ (e3 - 3) * (78 * 54621) = 78 * w3 := by rw [← hm]; ring
    have hr : 3 ^ (e3 - 3) * (100 * 42891) = 100 * U3 := by dsimp only [U3]; ring
    linarith only [h1, hl, hr]
  have hcov4 := covBad_lift_new_prime_pow (by decide : Nat.Prime 19) hw3_pos
    (coprime_3_7_17_gt17 e3 (by decide) (by decide)) hcov3 bad_le_3213 bad_run_3213
    (by linarith only [hU3_ge] : (2 + 1) * 19 + 23 ≤ U3) e4
  set w4 := w3 * 19 ^ e4
  set U4 := 19 ^ e4 * U3
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos (by decide) e4)
  have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
  have hU4_ge : 19 * 128673 ≤ U4 := Nat.mul_le_mul h4p hU3_ge
  have hrat4 : 78 * w4 ≤ 100 * U4 := by
    have h1 := Nat.mul_le_mul_left (19 ^ e4) hrat3
    linarith only [h1, show 19 ^ e4 * (78 * w3) = 78 * w4 by dsimp [w4]; ring,
      show 19 ^ e4 * (100 * U3) = 100 * U4 by dsimp [U4]; ring]
  have hcop45p : Nat.Coprime w4 23 :=
    Nat.Coprime.mul_left (coprime_3_7_17_gt17 e3 (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 23) hw4_pos hcop45p hcov4
    bad_le_3213 bad_run_3213 (by linarith only [hU4_ge] : (2 + 1) * 23 + 23 ≤ U4) e5
  set w5 := w4 * 23 ^ e5
  set U5 := 23 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hrat5 : 78 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (23 ^ e5) hrat4
    linarith only [h1, show 23 ^ e5 * (78 * w4) = 78 * w5 by dsimp [w5]; ring,
      show 23 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have h5p : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
  have hw5_ge : 71608131 ≤ w5 := by
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h1 : 3 ^ 4 * 7 * 17 ^ 2 * 19 * 23 ≤ w5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3p)) h4p) h5p
    have h2 : 71608131 = 3 ^ 4 * 7 * 17 ^ 2 * 19 * 23 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 56230101 ≤ U5 := by
    have h1 : 23 * (19 * 128673) ≤ U5 := Nat.mul_le_mul h5p hU4_ge
    have h2 : 56230101 = 23 * (19 * 128673) := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e3 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 25000 := by
    by_contra hge
    have hge' : 25000 ≤ p6 := not_lt.mp hge
    have h1 : 25000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 25000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 25000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 71608131 * 25000 * 25000 * 25000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (2 + 1) * p6 + 23 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_3213 bad_run_3213 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 78 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (78 * w5) = 78 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 5943474873 ≤ w6 := by
    have h1 : 71608131 * 83 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 5943474873 = 71608131 * 83 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 415000 := by
    by_contra hge
    have hge' : 415000 ≤ p7 := not_lt.mp hge
    have h1 : 415000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 415000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 5943474873 * 415000 * 415000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 23 ≤ U6 := by linarith only [hw6_ge, hrat6, hp7_lt]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_3213 bad_run_3213 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 78 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (78 * w6) = 78 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

lemma powSum_mul_sub_lt (p : ℕ) (hp : 1 < p) : ∀ e, (p - 1) * powSum p e < p * p ^ e
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    have ih := powSum_mul_sub_lt p hp e
    rw [powSum, pow_succ]
    have hmul : (p - 1) * (powSum p e * p + 1) = (p - 1) * powSum p e * p + (p - 1) := by ring
    have hstep : (p - 1) * powSum p e * p + p ≤ p * p ^ e * p := by
      have : ((p - 1) * powSum p e + 1) * p ≤ (p * p ^ e) * p :=
        Nat.mul_le_mul_right p ih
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

lemma d7_cases_of_le7 {w s : ℕ} (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w) (hle : ¬ 8 ≤ 2 * w - s) :
    2 * w - s = 2 ∨ 2 * w - s = 6 := by
  rcases hodd with ⟨k, rfl⟩
  rcases h4 with ⟨m, rfl⟩
  omega

lemma excess_mod4_of_odd {n sn : ℕ} (hodd : Odd n) (h4 : 4 ∣ sn) (hlt : 2 * n < sn) :
    (sn - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩
  rcases h4 with ⟨m, rfl⟩
  omega

lemma lt_div4_of_mul8 {w d p : ℕ} (hd : 8 ≤ d) (hlt : d * p < 2 * w) : 4 * p < w := by
  have h1 : 8 * p ≤ d * p := Nat.mul_le_mul_right p hd
  omega

/- ## Section 6: Main assembly for `3213_23` -/

lemma main_factored {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 4 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 83 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  have he3_3 : 3 ≤ e3 := le_trans (by decide : 3 ≤ 4) he3
  by_cases he3_big : 20 ≤ e3
  · exfalso
    have h3 : 3 ^ 20 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3_big
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 20 * 7 * 17 ^ 2 * 19 * 23 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he4_big : 7 ≤ e4
  · exfalso
    have h3 : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4 : 19 ^ 7 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 19) he4_big
    have h5 : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 7 * 23 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he5_big : 7 ≤ e5
  · exfalso
    have h3 : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 23 ^ 7 ≤ 23 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 23) he5_big
    have h6 : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 87 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 4 * 7 * 17 ^ 2 * 19 * 23 ^ 7 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5
  set s5 := 2456 * powSum 3 e3 * powSum 19 e4 * powSum 23 e5
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e3 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime (3 ^ e3) 7 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
    have hc2 : Nat.Coprime (3 ^ e3 * 7) (17 ^ 2) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right 2
    have hc3 : Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2) (19 ^ e4) :=
      (coprime_3_7_17_gt17 e3 (by decide) (by decide)).pow_right e4
    have hc4 : Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4) (23 ^ e5) :=
      (Nat.Coprime.mul_left (coprime_3_7_17_gt17 e3 (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h7 : sigma 1 7 = 8 := by
      have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm
      simpa [powSum] using this
    have h17 : sigma 1 (17 ^ 2) = 307 := by
      have := (powSum_eq_sigma (by decide : Nat.Prime 17) 2).symm
      simpa [powSum] using this
    rw [h7, h17, ← powSum_eq_sigma Nat.prime_three,
      ← powSum_eq_sigma (by decide : Nat.Prime 19), ← powSum_eq_sigma (by decide : Nat.Prime 23)]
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
  -- Divisibility of w7 and n by 9, 3, 17, P4, P5, and oddness
  have h9_w7 : 9 ∣ w7 := by
    have hd : 3 ^ 2 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 (by omega)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _
  have h3_w7 : 3 ∣ w7 := dvd_trans ⟨3, by norm_num⟩ h9_w7
  have h17_w7 : 17 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ⟨17, by norm_num⟩ _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (Nat.ne_of_gt he4)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h23_w7 : 23 ∣ w7 := by
    have hd : 23 ∣ 23 ^ e5 := dvd_pow_self 23 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((by decide : Odd 3).pow).mul (by decide)).mul (by decide : Odd (17 ^ 2))).mul
      ((by decide : Odd 19).pow)).mul ((by decide : Odd 23).pow)).mul hp6_odd.pow).mul hp7_odd.pow
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have h4_s7 : 4 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ⟨614, by norm_num⟩ _) _) _) _) _
  -- Step 1: Prove `8 ≤ 2 * w7 - s7` unconditionally via `check_all_triples`
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_cases : 2 * w7 - s7 = 2 ∨ 2 * w7 - s7 = 6 := d7_cases_of_le7 hodd_w7 h4_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ s7 := by
      intro q hqw hq2 hq6 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rcases hd7_cases with h2 | h6
      · rw [h2] at hqd; exact hq2 hqd
      · rw [h6] at hqd; exact hq6 hqd
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 he4 he5 he3_big he4_big he5_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h9_w7 (by decide) (by decide))
      (hnot_dvd h17_w7 (by decide) (by decide))
      (hnot_dvd h19_w7 (by decide) (by decide))
      (hnot_dvd h23_w7 (by decide) (by decide))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  -- Step 2: Lift `CovBad BAD3213` from `w7` to `n = w7 * p8 ^ e8` using `8 ≤ d7`
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he3 he4 he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 505195364205 ≤ w7 := by
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5p : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
    have h6p : 83 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 85 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 ^ 4 * 7 * 17 ^ 2 * 19 * 23 * 83 * 85 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3p)) h4p) h5p) h6p) h7p
    have h2 : 505195364205 = 3 ^ 4 * 7 * 17 ^ 2 * 19 * 23 * 83 * 85 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 78 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 23 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_3213 bad_run_3213 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 78 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (78 * w7) = 78 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  -- Step 3: Eliminate `E ∈ BAD3213` via the same `check_all_triples`
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD3213 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s7 _
    have hE_mod4 : E % 4 = 2 :=
      excess_mod4_of_odd hodd_n h4_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    have hE_cases : E = 2 ∨ E = 6 ∨ E = 14 := by
      simp only [BAD3213, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 14 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq2 hq6 hq14 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h2 | h6 | h14
      · rw [h2] at hqE; exact hq2 hqE
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h14] at hqE; exact hq14 hqE
    have hnot9_sn := hnot_sn h9_w7 (by decide) (by decide) (by decide)
    have hnot17_sn := hnot_sn h17_w7 (by decide) (by decide) (by decide)
    have hnot19_sn := hnot_sn h19_w7 (by decide) (by decide) (by decide)
    have hnot23_sn := hnot_sn h23_w7 (by decide) (by decide) (by decide)
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 he4 he5 he3_big he4_big he5_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot9_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot17_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot23_sn (dvd_mul_of_dvd_left h _))
    have hs7_14 : 14 < s7 := by
      have hpos : 1 ≤ powSum 3 e3 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 3 e3) (powSum_pos 19 e4))
          (powSum_pos 23 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 2456 * (powSum 3 e3 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_14 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      h3_w7 hnot9_sn hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, hx1_le, _⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, _, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, _, hx3e⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  have he2 : x2.2 = 1 := (hx2e rfl).symm
  have he3 : x3.2 = 2 := (hx3e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 ^ x1.2 * 7 * 17 ^ 2 * 19 ^ x4.2 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
        he2, he3]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx1_le hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox3213_23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.OddWeirdBox3213_23.main
