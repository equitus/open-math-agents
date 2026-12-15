import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2`

Proves `closes [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (613, 1, false)] 615 2 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Forced exponents:** Both remaining prime exponents are forced to `1` directly from `n < 10 ^ 21`
   (and for `693_7cb_31_613_r2`, `e7 = 3`, `e31 = 1` are forced by abundant proper divisors, and `e613 = 1`
   from `deficient_lower_p` and `n < 10 ^ 21`).
2. **Unconditional `CovBad` lift to `n`:** `BAD693` lifts unconditionally across all fixed prime powers
   and both remaining primes `p_a, p_b` directly from `n < 10 ^ 21`.
3. **Chunked `decide +kernel` elimination:** Eliminates all remaining `E ∈ [6]` across
   `202487 ≤ p_a ≤ 285591` in 12 kernel certificates.
-/

namespace OMA.OddWeirdBox693_7cb_31_613_r2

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

/- ## Section 3: `CovBad` base `693 = 3^2 * 7 * 11` (`BAD693 = [2, 5, 6, 26, 59]`, `step = 2`) -/

def BAD693 : List ℕ := [2, 5, 6, 26, 59]

lemma ok_props_bad693 : checkBadProps BAD693 59 2 = true := by decide
lemma bad_le_693 : ∀ b ∈ BAD693, b ≤ 59 := (checkBadProps_sound ok_props_bad693).1
lemma bad_run_693 : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BAD693 := (checkBadProps_sound ok_props_bad693).2

lemma ok_cov_693 :
    checkCovBad BAD693 59 693 495 [1, 3, 7, 9, 11, 21, 33, 63, 77, 99, 231] [] = true := by
  decide +kernel

lemma ok_mod_693_7 : checkModCover 693 7 13 [1, 3, 9] = true := by decide +kernel

lemma covBad_base_693 : CovBad BAD693 693 495 := by
  have h := covBad_of_check ok_cov_693
  simpa using h

lemma covBad_lift_693_e7 (e2 : ℕ) (he2 : 1 ≤ e2) :
    CovBad BAD693 (3 ^ 2 * 7 ^ e2 * 11) (7 ^ (e2 - 1) * 495) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 693)
    covBad_base_693 bad_le_693 ok_mod_693_7 (by decide : 7 * (59 + 1) + 13 ≤ 495 + 1) (e2 - 1)
  have hm : 693 * 7 ^ (e2 - 1) = 3 ^ 2 * 7 ^ e2 * 11 := by
    have hp7 : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    calc 693 * 7 ^ (e2 - 1) = 3 ^ 2 * (7 ^ 1 * 7 ^ (e2 - 1)) * 11 := by ring
      _ = 3 ^ 2 * 7 ^ e2 * 11 := by rw [hp7]
  rwa [hm] at h1

/- ## Section 4: Fast pure-`ℕ` `rem=2` checker for `693_7cb_31_613_r2` -/

def W_BASE : ℕ := 12260412549
def S_BASE : ℕ := 24520704000

def hasSmallFactor73 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0 || Nat.beq (p % 47) 0 || Nat.beq (p % 53) 0 ||
  Nat.beq (p % 59) 0 || Nat.beq (p % 61) 0 || Nat.beq (p % 67) 0 || Nat.beq (p % 71) 0 ||
  Nat.beq (p % 73) 0

def hasKill (s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 19) 0 || Nat.beq (s % 31) 0 || Nat.beq (s % 613) 0

def checkEOne (w s p d E : ℕ) : Bool :=
  if Nat.ble s E || !Nat.beq ((s - E) % d) 0 then true
  else
    let q := (s - E) / d
    Nat.ble q p || Nat.ble LIMIT (w * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      hasSmallFactor73 q || hasKill (q + 1)

def checkP (p : ℕ) : Bool :=
  if Nat.blt p 202487 || Nat.blt 285591 p || hasSmallFactor73 p || hasKill (p + 1) then true
  else
    let w := W_BASE * p
    let s := S_BASE * (p + 1)
    if Nat.ble (2 * w) s then true
    else
      let d := 2 * w - s
      checkEOne w s p d 6

def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | b, k + 1 =>
    MOD210_COP.all (fun r => checkP (b + r)) && checkRange (b + 210) k

lemma hasSmallFactor73_false_of_prime {p : ℕ} (hp : p.Prime) (hp73 : 73 < p) :
    hasSmallFactor73 p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [hasSmallFactor73,
    beq_false (nd 11 (by decide) (by omega)), beq_false (nd 13 (by decide) (by omega)),
    beq_false (nd 17 (by decide) (by omega)), beq_false (nd 19 (by decide) (by omega)),
    beq_false (nd 23 (by decide) (by omega)), beq_false (nd 29 (by decide) (by omega)),
    beq_false (nd 31 (by decide) (by omega)), beq_false (nd 37 (by decide) (by omega)),
    beq_false (nd 41 (by decide) (by omega)), beq_false (nd 43 (by decide) (by omega)),
    beq_false (nd 47 (by decide) (by omega)), beq_false (nd 53 (by decide) (by omega)),
    beq_false (nd 59 (by decide) (by omega)), beq_false (nd 61 (by decide) (by omega)),
    beq_false (nd 67 (by decide) (by omega)), beq_false (nd 71 (by decide) (by omega)),
    beq_false (nd 73 (by decide) (by omega)), Bool.false_or]

lemma hasKill_false {s : ℕ} (h7 : s % 7 ≠ 0) (h11 : s % 11 ≠ 0) (h19 : s % 19 ≠ 0) (h31 : s % 31 ≠ 0) (h613 : s % 613 ≠ 0) : hasKill s = false := by
  simp only [hasKill, beq_false h7, beq_false h11, beq_false h19, beq_false h31, beq_false h613, Bool.false_or]

lemma checkRange_mem : ∀ (k b i : ℕ), i < k → checkRange b k = true →
    MOD210_COP.all (fun r => checkP (b + 210 * i + r)) = true
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, 0, _, hchk => by
      simp only [checkRange, Bool.and_eq_true] at hchk
      simpa using hchk.1
  | k + 1, b, i + 1, hi, hchk => by
      simp only [checkRange, Bool.and_eq_true] at hchk
      have ih := checkRange_mem k (b + 210) i (by omega) hchk.2
      have heq : b + 210 + 210 * i = b + 210 * (i + 1) := by ring
      rwa [heq] at ih

lemma checkP_of_range {p q0 k : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hlo : q0 ≤ p / 210) (hhi : p / 210 < q0 + k) (hchk : checkRange (q0 * 210) k = true) :
    checkP p = true := by
  have hr : p % 210 ∈ MOD210_COP := mod210_cop_of_prime hp hp7
  have hall := checkRange_mem k (q0 * 210) (p / 210 - q0) (by omega) hchk
  have h1 := List.all_eq_true.mp hall (p % 210) hr
  have hp_eq : q0 * 210 + 210 * (p / 210 - q0) + p % 210 = p := by omega
  rwa [hp_eq] at h1

lemma checkEOne_sound {w s p1 p2 E : ℕ}
    (hp2 : p2.Prime) (hp2_73 : 73 < p2) (hp12 : p1 + 2 ≤ p2)
    (hlim : w * p2 < LIMIT) (hab : 2 * (w * p2) < s * (p2 + 1)) (hdef : s < 2 * w)
    (hkill2 : hasKill (p2 + 1) = false)
    (hchk : checkEOne w s p1 (2 * w - s) E = true)
    (hE : s * (p2 + 1) - 2 * (w * p2) = E) : False := by
  set d := 2 * w - s
  have hdp : d * p2 + E = s := by
    have hmul : d * p2 + s * p2 = 2 * (w * p2) := by
      have : d + s = 2 * w := by omega
      calc d * p2 + s * p2 = (d + s) * p2 := by ring
        _ = 2 * w * p2 := by rw [this]
        _ = 2 * (w * p2) := by ring
    have hsp : s * (p2 + 1) = s * p2 + s := by ring
    omega
  have hEs : E < s := by
    have hdpos : 0 < d := by omega
    have hdp_pos : 0 < d * p2 := Nat.mul_pos hdpos hp2.pos
    omega
  have hsub : s - E = d * p2 := by omega
  have hmod : (s - E) % d = 0 := by rw [hsub]; exact Nat.mul_mod_right d p2
  have hdiv : (s - E) / d = p2 := by rw [hsub]; exact Nat.mul_div_right p2 (by omega)
  simp only [checkEOne] at hchk
  rw [ble_false hEs, Nat.beq_eq.mpr hmod] at hchk
  simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have hns := prime_not_dvd_small hp2 (by omega)
  have hf73 := hasSmallFactor73_false_of_prime hp2 hp2_73
  rw [ble_false (by omega : p1 < p2), ble_false hlim,
      beq_false hns.1, beq_false hns.2.1, beq_false hns.2.2.1, beq_false hns.2.2.2,
      hf73, hkill2] at hchk
  exact Bool.false_ne_true hchk

lemma checkP_sound {p1 p2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1_lo : 202487 ≤ p1) (hp1_ub : p1 ≤ 285591) (hp12 : p1 + 2 ≤ p2)
    (hdef1 : 24520704000 * (p1 + 1) < 2 * (12260412549 * p1))
    (hlim : 12260412549 * p1 * p2 < LIMIT)
    (hab : 2 * (12260412549 * p1 * p2) < 24520704000 * (p1 + 1) * (p2 + 1))
    (hkill1 : hasKill (p1 + 1) = false) (hkill2 : hasKill (p2 + 1) = false)
    (hchk : checkP p1 = true)
    (hE : 24520704000 * (p1 + 1) * (p2 + 1) - 2 * (12260412549 * p1 * p2) = 6) : False := by
  have hp1_73 : 73 < p1 := by omega
  have hp2_73 : 73 < p2 := by omega
  simp only [checkP, W_BASE, S_BASE] at hchk
  rw [blt_false hp1_lo, blt_false hp1_ub, hasSmallFactor73_false_of_prime hp1 hp1_73, hkill1] at hchk
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [ble_false hdef1, Bool.false_eq_true, ↓reduceIte] at hchk
  exact checkEOne_sound hp2 hp2_73 hp12 hlim hab hdef1 hkill2 hchk hE

/- ### Chunked kernel certificates for `693_7cb_31_613_r2` (`12` chunks, `202487 ≤ p ≤ 285591`) -/

private theorem cert_chunk_0 : checkRange 202440 35 = true := by decide +kernel
private theorem cert_chunk_1 : checkRange 209790 35 = true := by decide +kernel
private theorem cert_chunk_2 : checkRange 217140 35 = true := by decide +kernel
private theorem cert_chunk_3 : checkRange 224490 35 = true := by decide +kernel
private theorem cert_chunk_4 : checkRange 231840 35 = true := by decide +kernel
private theorem cert_chunk_5 : checkRange 239190 35 = true := by decide +kernel
private theorem cert_chunk_6 : checkRange 246540 35 = true := by decide +kernel
private theorem cert_chunk_7 : checkRange 253890 35 = true := by decide +kernel
private theorem cert_chunk_8 : checkRange 261240 35 = true := by decide +kernel
private theorem cert_chunk_9 : checkRange 268590 35 = true := by decide +kernel
private theorem cert_chunk_10 : checkRange 275940 35 = true := by decide +kernel
private theorem cert_chunk_11 : checkRange 283290 11 = true := by decide +kernel
private lemma ok_all_p {p : ℕ} (hp : p.Prime) (hlo : 202487 ≤ p) (hub : p ≤ 285591) : checkP p = true := by
  by_cases hlt : p / 210 < 1174
  · by_cases hlt : p / 210 < 1069
    · by_cases hlt : p / 210 < 999
      · have hq_lo : 964 ≤ p / 210 := by omega
        have hq_hi : p / 210 < 964 + 35 := by omega
        exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_0
      · by_cases hlt : p / 210 < 1034
        · have hq_lo : 999 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 999 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_1
        · have hq_lo : 1034 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1034 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_2
    · by_cases hlt : p / 210 < 1104
      · have hq_lo : 1069 ≤ p / 210 := by omega
        have hq_hi : p / 210 < 1069 + 35 := by omega
        exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_3
      · by_cases hlt : p / 210 < 1139
        · have hq_lo : 1104 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1104 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_4
        · have hq_lo : 1139 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1139 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_5
  · by_cases hlt : p / 210 < 1279
    · by_cases hlt : p / 210 < 1209
      · have hq_lo : 1174 ≤ p / 210 := by omega
        have hq_hi : p / 210 < 1174 + 35 := by omega
        exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_6
      · by_cases hlt : p / 210 < 1244
        · have hq_lo : 1209 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1209 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_7
        · have hq_lo : 1244 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1244 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_8
    · by_cases hlt : p / 210 < 1314
      · have hq_lo : 1279 ≤ p / 210 := by omega
        have hq_hi : p / 210 < 1279 + 35 := by omega
        exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_9
      · by_cases hlt : p / 210 < 1349
        · have hq_lo : 1314 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1314 + 35 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_10
        · have hq_lo : 1349 ≤ p / 210 := by omega
          have hq_hi : p / 210 < 1349 + 11 := by omega
          exact checkP_of_range hp (by omega) hq_lo hq_hi cert_chunk_11

/- ## Section 5: `CovBad` lift and main assembly -/

lemma covBad_base_w : CovBad BAD693 12260412549 8757437535 := by
  have h1 : CovBad BAD693 (3 ^ 2 * 7 ^ 3 * 11) (7 ^ (3 - 1) * 495) := covBad_lift_693_e7 3 (by decide)
  have h1' : CovBad BAD693 33957 24255 := by
    have ha : 3 ^ 2 * 7 ^ 3 * 11 = 33957 := by norm_num
    have hb : 7 ^ (3 - 1) * 495 = 24255 := by norm_num
    rwa [ha, hb] at h1
  have hc19 : Nat.Coprime 33957 19 := by
    rw [show (33957 : ℕ) = 3 ^ 2 * 7 ^ 3 * 11 by norm_num]
    exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 19)).mpr (by norm_num)))
  have h2 := covBad_lift_new_prime_pow (by norm_num : Nat.Prime 19) (by norm_num : 0 < 33957)
    hc19 h1' bad_le_693 bad_run_693 (by norm_num : (2 + 1) * 19 + 59 ≤ 24255) 1
  have hc31 : Nat.Coprime (33957 * 19 ^ 1) 31 := by
    rw [show (33957 : ℕ) = 3 ^ 2 * 7 ^ 3 * 11 by norm_num, pow_one]
    exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 31)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by norm_num)))
  have h3 := covBad_lift_new_prime_pow (by norm_num : Nat.Prime 31) (by norm_num : 0 < 33957 * 19 ^ 1)
    hc31 h2 bad_le_693 bad_run_693
    (by norm_num : (2 + 1) * 31 + 59 ≤ 19 ^ 1 * 24255) 1
  have hc613 : Nat.Coprime (33957 * 19 ^ 1 * 31 ^ 1) 613 := by
    rw [show (33957 : ℕ) = 3 ^ 2 * 7 ^ 3 * 11 by norm_num, pow_one, pow_one]
    exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 613)).mpr (by norm_num)))
  have h4 := covBad_lift_new_prime_pow (by norm_num : Nat.Prime 613) (by norm_num : 0 < 33957 * 19 ^ 1 * 31 ^ 1)
    hc613 h3 bad_le_693 bad_run_693
    (by norm_num : (2 + 1) * 613 + 59 ≤ 31 ^ 1 * (19 ^ 1 * 24255)) 1
  have hw : 33957 * 19 ^ 1 * 31 ^ 1 * 613 ^ 1 = 12260412549 := by norm_num
  have hu : 613 ^ 1 * (31 ^ 1 * (19 ^ 1 * 24255)) = 8757437535 := by norm_num
  rwa [hw, hu] at h4

lemma coprime_wbase_gt {p : ℕ} (hp : p.Prime) (hgt : 613 < p) : Nat.Coprime 12260412549 p := by
  have hd : ∀ q : ℕ, q.Prime → q < p → Nat.Coprime q p := fun q hq hlt =>
    (Nat.coprime_primes hq hp).mpr (by omega)
  have heq : 12260412549 = 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 613 := by norm_num
  rw [heq]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((hd 3 Nat.prime_three (by omega)).pow_left 2)
    ((hd 7 (by decide) (by omega)).pow_left 3))
    (hd 11 (by decide) (by omega)))
    (hd 19 (by decide) (by omega)))
    (hd 31 (by decide) (by omega)))
    (hd 613 (by norm_num) (by omega))

lemma sigma_wbase : sigma 1 12260412549 = 24520704000 := by
  have heq : (12260412549 : ℕ) = 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 613 := by norm_num
  rw [heq]
  have hc_5 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19 * 31) 613 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 613)).mpr (by norm_num)))
  have hc_4 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19) 31 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 31)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by norm_num)))
  have hc_3 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11) 19 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 19)).mpr (by norm_num)))
  have hc_2 : Nat.Coprime (3 ^ 2 * 7 ^ 3) 11 := (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 3))
  have hc_1 : Nat.Coprime (3 ^ 2) (7 ^ 3) := ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)).mpr (by norm_num)).pow_left 2).pow_right 3)
  rw [sigma_mul_coprime hc_5, sigma_mul_coprime hc_4, sigma_mul_coprime hc_3, sigma_mul_coprime hc_2, sigma_mul_coprime hc_1]
  have hs_1 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma Nat.prime_three 2]; simp only [powSum]
  have hs_2 : sigma 1 (7 ^ 3) = 400 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 7) 3]; simp only [powSum]
  have hs_3 : sigma 1 11 = 12 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 11) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
  have hs_4 : sigma 1 19 = 20 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 19) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
  have hs_5 : sigma 1 31 = 32 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 31) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
  have hs_6 : sigma 1 613 = 614 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 613) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
  rw [hs_1, hs_2, hs_3, hs_4, hs_5, hs_6]

lemma main_factored {n p1 e1 p2 e2 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1_lo : 615 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hn_eq : n = 12260412549 * p1 ^ e1 * p2 ^ e2) :
    n.Pseudoperfect := by
  have hcop1p : Nat.Coprime 12260412549 p1 := coprime_wbase_gt hp1 (by omega)
  have hcop1 : Nat.Coprime 12260412549 (p1 ^ e1) := hcop1p.pow_right e1
  have hcop2p : Nat.Coprime (12260412549 * p1 ^ e1) p2 :=
    Nat.Coprime.mul_left (coprime_wbase_gt hp2 (by omega))
      (coprime_pow_prime_of_lt hp1 hp2 (by omega))
  have hcop2 : Nat.Coprime (12260412549 * p1 ^ e1) (p2 ^ e2) := hcop2p.pow_right e2
  have hsig1 : sigma 1 (12260412549 * p1 ^ e1) = 24520704000 * powSum p1 e1 := by
    rw [sigma_mul_coprime hcop1, sigma_wbase, powSum_eq_sigma hp1]
  have hsig_n : sigma 1 n = 24520704000 * powSum p1 e1 * powSum p2 e2 := by
    rw [hn_eq, sigma_mul_coprime hcop2, hsig1, powSum_eq_sigma hp2]
  have hdef1 : 24520704000 * powSum p1 e1 < 2 * (12260412549 * p1 ^ e1) := by
    rw [← hsig1]
    apply deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨⟨p2 ^ e2, hn_eq⟩, ?_⟩))
    rw [hn_eq]
    exact lt_mul_of_one_lt_right (Nat.mul_pos (by norm_num) (pow_pos hp1.pos e1))
      (lt_of_lt_of_le hp2.one_lt (Nat.le_self_pow (Nat.ne_of_gt he2) p2))
  have hab_raw : 2 * (12260412549 * p1 ^ e1 * p2 ^ e2) < 24520704000 * powSum p1 e1 * powSum p2 e2 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    rwa [hsig_n, hn_eq] at h2n
  have hlo : 202487 ≤ p1 := by
    have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12260412549 - 24520704000)
      (deficient_lower_p hp1.pos he1 (by norm_num : 24520704000 < 2 * 12260412549) hdef1)
    have hv : 24520704000 / (2 * 12260412549 - 24520704000) + 1 = 202487 := by norm_num
    omega
  have hub : p1 ≤ 285591 := by
    by_contra hgt
    have h1 : 285592 ≤ p1 ^ e1 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he1) p1)
    have h2 : 285594 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he2) p2)
    have hbig : 12260412549 * 285592 * 285594 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he1_eq : e1 = 1 := by
    by_contra hne
    have h2 : 2 ≤ e1 := by omega
    have h1p : 202487 ^ 2 ≤ p1 ^ e1 := le_trans (Nat.pow_le_pow_left hlo 2) (Nat.pow_le_pow_right hp1.pos h2)
    have h2p : 202489 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he2) p2)
    have hbig : 12260412549 * 202487 ^ 2 * 202489 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1p) h2p
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he2_eq : e2 = 1 := by
    by_contra hne
    have h2 : 2 ≤ e2 := by omega
    have h1p : 202487 ≤ p1 ^ e1 := le_trans hlo (Nat.le_self_pow (Nat.ne_of_gt he1) p1)
    have h2p : 202489 ^ 2 ≤ p2 ^ e2 := le_trans (Nat.pow_le_pow_left (by omega : 202489 ≤ p2) 2) (Nat.pow_le_pow_right hp2.pos h2)
    have hbig : 12260412549 * 202487 * 202489 ^ 2 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1p) h2p
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  subst he1_eq he2_eq
  simp only [pow_one, powSum, one_mul] at hn_eq hsig1 hsig_n hdef1 hab_raw hcop1 hcop2p hcop2
  have hp2_ub : p2 ≤ 402807 := by
    by_contra hgt
    have hbig : 12260412549 * 202487 * 402808 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) (by omega)
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hcov1 := covBad_lift_new_prime_pow hp1 (by norm_num : 0 < 12260412549) hcop1p covBad_base_w
    bad_le_693 bad_run_693 (by omega : (2 + 1) * p1 + 59 ≤ 8757437535) 1
  simp only [pow_one] at hcov1
  have hU1_ge : 202487 * 8757437535 ≤ p1 * 8757437535 := Nat.mul_le_mul_right 8757437535 hlo
  have hcov_n := covBad_lift_new_prime_pow hp2 (Nat.mul_pos (by norm_num) hp1.pos) hcop2p hcov1
    bad_le_693 bad_run_693 (by linarith only [hp2_ub, hU1_ge] : (2 + 1) * p2 + 59 ≤ p1 * 8757437535) 1
  simp only [pow_one] at hcov_n
  rw [← hn_eq] at hcov_n
  set Un := p2 * (p1 * 8757437535)
  have hrat_n : 495 * n ≤ 693 * Un := by
    have hb : 495 * 12260412549 ≤ 693 * 8757437535 := by norm_num
    have h1 := Nat.mul_le_mul_left (p1 * p2) hb
    rw [hn_eq]
    linarith only [h1,
      show p1 * p2 * (495 * 12260412549) = 495 * (12260412549 * p1 * p2) by ring,
      show p1 * p2 * (693 * 8757437535) = 693 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have h1 := excess_lt_div9 hp2 (by omega : 19 ≤ p2) (by decide : 1 ≤ 1)
      (by rw [hsig1]; exact hdef1) (by simpa [pow_one] using hcop2)
    simpa [pow_one, ← hn_eq] using h1
  have hodd_n : Odd n := by
    have hw_odd : Odd 12260412549 := ⟨6130206274, by norm_num⟩
    have hp1_odd : Odd p1 := hp1.odd_of_ne_two (by omega)
    have hp2_odd : Odd p2 := hp2.odd_of_ne_two (by omega)
    rw [hn_eq]; exact (hw_odd.mul hp1_odd).mul hp2_odd
  have hE_not_bad : E ∉ BAD693 := by
    intro hmem
    have h3_n : 3 ∣ n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨4086804183, by norm_num⟩ : 3 ∣ 12260412549) _) _
    have h12_sn : 12 ∣ sigma 1 n := by
      rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨2043392000, by norm_num⟩ : 12 ∣ 24520704000) _) _
    have hE_mod12 : E % 12 = 6 := by
      rcases hodd_n with ⟨k, hk⟩; rcases h3_n with ⟨a, ha⟩; rcases h12_sn with ⟨m, hm⟩
      have : 2 * n < sigma 1 n := by rw [hsig_n, hn_eq]; exact hab_raw
      dsimp only [E]; omega
    have hE_cases : E = 6 := by
      simp only [BAD693, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · exact h
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
      · rw [h] at hE_mod12; exact absurd hE_mod12 (by decide)
    have hnot_sn : ∀ {q : ℕ}, q ∣ 12260412549 → ¬ q ∣ 6 → ¬ q ∣ sigma 1 n := by
      intro q hqw hq6 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqw _) _
      have hqE : q ∣ E := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rw [hE_cases] at hqE; exact hq6 hqE
    have hnot7_sn := hnot_sn (⟨1751487507, by norm_num⟩ : 7 ∣ 12260412549) (by norm_num)
    have hnot11_sn := hnot_sn (⟨1114582959, by norm_num⟩ : 11 ∣ 12260412549) (by norm_num)
    have hnot19_sn := hnot_sn (⟨645284871, by norm_num⟩ : 19 ∣ 12260412549) (by norm_num)
    have hnot31_sn := hnot_sn (⟨395497179, by norm_num⟩ : 31 ∣ 12260412549) (by norm_num)
    have hnot613_sn := hnot_sn (⟨20000673, by norm_num⟩ : 613 ∣ 12260412549) (by norm_num)
    have hkill1 : hasKill (p1 + 1) = false := hasKill_false
      (fun h0 => hnot7_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot19_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot31_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot613_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
    have hkill2 : hasKill (p2 + 1) = false := hasKill_false
      (fun h0 => hnot7_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot19_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot31_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot613_sn (by rw [hsig_n]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    have hE_eq : E = 24520704000 * (p1 + 1) * (p2 + 1) - 2 * (12260412549 * p1 * p2) := by
      dsimp only [E]; rw [hsig_n, hn_eq]
    rw [hE_eq] at hE_cases
    exact checkP_sound hp1 hp2 hlo hub hp12 hdef1 (hn_eq ▸ hsize) hab_raw hkill1 hkill2
      (ok_all_p hp1 hlo hub) hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, _, hx3e⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, _, hx4e⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨x6, xs6, ⟨_, hx6p, hx6_le, _⟩, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  dsimp only at hx2_le hx5_le hx6_le
  have he1 : x1.2 = 2 := (hx1e rfl).symm
  have he3 : x3.2 = 1 := (hx3e rfl).symm
  have he4 : x4.2 = 1 := (hx4e rfl).symm
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | _⟩⟩
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp1_lo, _, hp1, _, he_p1, hp12, _, hp2, _, he_p2, _⟩
    have hn_raw : n = 3 ^ 2 * 7 ^ x2.2 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 * p1 ^ e1 * p2 ^ e2 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p,
        he1, he3, he4]
      ring
    have hgt1_tail : 1 < p1 ^ e1 * p2 ^ e2 := by
      have h1 : 1 < p1 ^ e1 := lt_of_lt_of_le hp1.one_lt (Nat.le_self_pow (Nat.ne_of_gt he_p1) p1)
      have h2 : 1 < p2 ^ e2 := lt_of_lt_of_le hp2.one_lt (Nat.le_self_pow (Nat.ne_of_gt he_p2) p2)
      exact lt_trans h1 (lt_mul_of_one_lt_right (by omega) h2)
    have he2 : x2.2 = 3 := by
      by_contra hne
      have h4 : 4 ≤ x2.2 := by omega
      have hdvd : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 613 ∣ n := by
        rw [hn_raw]
        rcases Nat.pow_dvd_pow 7 h4 with ⟨k2, hk2⟩
        rcases dvd_pow_self 31 (by omega : x5.2 ≠ 0) with ⟨k5, hk5⟩
        rcases dvd_pow_self 613 (by omega : x6.2 ≠ 0) with ⟨k6, hk6⟩
        exact ⟨k2 * k5 * k6 * (p1 ^ e1 * p2 ^ e2), by rw [hk2, hk5, hk6]; ring⟩
      have hlt : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 613 < n := by
        rw [hn_raw]
        have hb : 3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 613 ≤ 3 ^ 2 * 7 ^ x2.2 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 := by
          have h2p : 7 ^ 4 ≤ 7 ^ x2.2 := Nat.pow_le_pow_right (by decide) h4
          have h5p : 31 ≤ 31 ^ x5.2 := Nat.le_self_pow (by omega) 31
          have h6p : 613 ≤ 613 ^ x6.2 := Nat.le_self_pow (by omega) 613
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_left (3 ^ 2) h2p))) h5p) h6p
        have hm : 3 ^ 2 * 7 ^ x2.2 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 * (p1 ^ e1 * p2 ^ e2) =
            3 ^ 2 * 7 ^ x2.2 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 * p1 ^ e1 * p2 ^ e2 := by ring
        rw [← hm]; exact lt_of_le_of_lt hb (lt_mul_of_one_lt_right (by positivity) hgt1_tail)
      have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
      have hsig : sigma 1 (3 ^ 2 * 7 ^ 4 * 11 * 19 * 31 * 613) = 171706229760 := by
        have hc_5 : Nat.Coprime (3 ^ 2 * 7 ^ 4 * 11 * 19 * 31) 613 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 4)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 613)).mpr (by norm_num)))
        have hc_4 : Nat.Coprime (3 ^ 2 * 7 ^ 4 * 11 * 19) 31 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 4)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 31)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by norm_num)))
        have hc_3 : Nat.Coprime (3 ^ 2 * 7 ^ 4 * 11) 19 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 4)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 19)).mpr (by norm_num)))
        have hc_2 : Nat.Coprime (3 ^ 2 * 7 ^ 4) 11 := (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 4))
        have hc_1 : Nat.Coprime (3 ^ 2) (7 ^ 4) := ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)).mpr (by norm_num)).pow_left 2).pow_right 4)
        rw [sigma_mul_coprime hc_5, sigma_mul_coprime hc_4, sigma_mul_coprime hc_3, sigma_mul_coprime hc_2, sigma_mul_coprime hc_1]
        have hs_1 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma Nat.prime_three 2]; simp only [powSum]
        have hs_2 : sigma 1 (7 ^ 4) = 2801 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 7) 4]; simp only [powSum]
        have hs_3 : sigma 1 11 = 12 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 11) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        have hs_4 : sigma 1 19 = 20 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 19) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        have hs_5 : sigma 1 31 = 32 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 31) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        have hs_6 : sigma 1 613 = 614 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 613) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        rw [hs_1, hs_2, hs_3, hs_4, hs_5, hs_6]
      rw [hsig] at hdef; norm_num at hdef
    have he5 : x5.2 = 1 := by
      by_contra hne
      have h2 : 2 ≤ x5.2 := by omega
      have hdvd : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 613 ∣ n := by
        rw [hn_raw, he2]
        rcases Nat.pow_dvd_pow 31 h2 with ⟨k5, hk5⟩
        rcases dvd_pow_self 613 (by omega : x6.2 ≠ 0) with ⟨k6, hk6⟩
        exact ⟨k5 * k6 * (p1 ^ e1 * p2 ^ e2), by rw [hk5, hk6]; ring⟩
      have hlt : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 613 < n := by
        rw [hn_raw, he2]
        have hb : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 613 ≤ 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 := by
          have h5p : 31 ^ 2 ≤ 31 ^ x5.2 := Nat.pow_le_pow_right (by decide) h2
          have h6p : 613 ≤ 613 ^ x6.2 := Nat.le_self_pow (by omega) 613
          exact Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 2 * 7 ^ 3 * 11 * 19) h5p) h6p
        have hm : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 * (p1 ^ e1 * p2 ^ e2) =
            3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ x5.2 * 613 ^ x6.2 * p1 ^ e1 * p2 ^ e2 := by ring
        rw [← hm]; exact lt_of_le_of_lt hb (lt_mul_of_one_lt_right (by positivity) hgt1_tail)
      have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
      have hsig : sigma 1 (3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2 * 613) = 760908096000 := by
        have hc_5 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 ^ 2) 613 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 613)).mpr (by norm_num))) (((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2))
        have hc_4 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19) (31 ^ 2) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 2).pow_right 2) ((((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 3).pow_right 2)) (((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_right 2)) (((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_right 2))
        have hc_3 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11) 19 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 19)).mpr (by norm_num)))
        have hc_2 : Nat.Coprime (3 ^ 2 * 7 ^ 3) 11 := (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 3))
        have hc_1 : Nat.Coprime (3 ^ 2) (7 ^ 3) := ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)).mpr (by norm_num)).pow_left 2).pow_right 3)
        rw [sigma_mul_coprime hc_5, sigma_mul_coprime hc_4, sigma_mul_coprime hc_3, sigma_mul_coprime hc_2, sigma_mul_coprime hc_1]
        have hs_1 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma Nat.prime_three 2]; simp only [powSum]
        have hs_2 : sigma 1 (7 ^ 3) = 400 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 7) 3]; simp only [powSum]
        have hs_3 : sigma 1 11 = 12 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 11) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        have hs_4 : sigma 1 19 = 20 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 19) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        have hs_5 : sigma 1 (31 ^ 2) = 993 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 31) 2]; simp only [powSum]
        have hs_6 : sigma 1 613 = 614 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 613) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
        rw [hs_1, hs_2, hs_3, hs_4, hs_5, hs_6]
      rw [hsig] at hdef; norm_num at hdef
    have he6 : x6.2 = 1 := by
      by_contra hne
      by_cases h3 : 3 ≤ x6.2
      · have h6p : 613 ^ 3 ≤ 613 ^ x6.2 := Nat.pow_le_pow_right (by decide) h3
        have hp1p : 615 ≤ p1 ^ e1 := le_trans hp1_lo (Nat.le_self_pow (Nat.ne_of_gt he_p1) p1)
        have hp2p : 617 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he_p2) p2)
        have hbig : 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 613 ^ 3 * 615 * 617 ≤ n := by
          rw [hn_raw, he2, he5, pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6p) hp1p) hp2p
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      · have hx62 : x6.2 = 2 := by omega
        have hn2 : n = 7515632892537 * p1 ^ e1 * p2 ^ e2 := by
          rw [hn_raw, he2, he5, hx62, pow_one]; ring
        have hcop_613_2 : Nat.Coprime 7515632892537 (p1 ^ e1) := by
          have heq : 7515632892537 = 12260412549 * 613 := by norm_num
          rw [heq]
          exact (Nat.Coprime.mul_left (coprime_wbase_gt hp1 (by omega))
            ((Nat.coprime_primes (by norm_num) hp1).mpr (by omega))).pow_right e1
        have hsig_613_2 : sigma 1 (7515632892537 * p1 ^ e1) = 15031231488000 * powSum p1 e1 := by
          rw [sigma_mul_coprime hcop_613_2, powSum_eq_sigma hp1]
          have hs : sigma 1 7515632892537 = 15031231488000 := by
            have heq : (7515632892537 : ℕ) = 3 ^ 2 * 7 ^ 3 * 11 * 19 * 31 * 613 ^ 2 := by norm_num
            rw [heq]
            have hc_5 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19 * 31) (613 ^ 2) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 2).pow_right 2) ((((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_left 3).pow_right 2)) (((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_right 2)) (((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_right 2)) (((Nat.coprime_primes (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 613)).mpr (by norm_num)).pow_right 2))
            have hc_4 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11 * 19) 31 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 31)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 31)).mpr (by norm_num))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 31)).mpr (by norm_num)))
            have hc_3 : Nat.Coprime (3 ^ 2 * 7 ^ 3 * 11) 19 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 19)).mpr (by norm_num)).pow_left 3)) ((Nat.coprime_primes (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 19)).mpr (by norm_num)))
            have hc_2 : Nat.Coprime (3 ^ 2 * 7 ^ 3) 11 := (Nat.Coprime.mul_left (((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 2) (((Nat.coprime_primes (by norm_num : Nat.Prime 7) (by norm_num : Nat.Prime 11)).mpr (by norm_num)).pow_left 3))
            have hc_1 : Nat.Coprime (3 ^ 2) (7 ^ 3) := ((((Nat.coprime_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7)).mpr (by norm_num)).pow_left 2).pow_right 3)
            rw [sigma_mul_coprime hc_5, sigma_mul_coprime hc_4, sigma_mul_coprime hc_3, sigma_mul_coprime hc_2, sigma_mul_coprime hc_1]
            have hs_1 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma Nat.prime_three 2]; simp only [powSum]
            have hs_2 : sigma 1 (7 ^ 3) = 400 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 7) 3]; simp only [powSum]
            have hs_3 : sigma 1 11 = 12 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 11) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
            have hs_4 : sigma 1 19 = 20 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 19) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
            have hs_5 : sigma 1 31 = 32 := by have := powSum_eq_sigma (by norm_num : Nat.Prime 31) 1; rw [pow_one] at this; rw [← this]; simp only [powSum]
            have hs_6 : sigma 1 (613 ^ 2) = 376383 := by rw [← powSum_eq_sigma (by norm_num : Nat.Prime 613) 2]; simp only [powSum]
            rw [hs_1, hs_2, hs_3, hs_4, hs_5, hs_6]
          rw [hs]
        have hdef1 : 15031231488000 * powSum p1 e1 < 2 * (7515632892537 * p1 ^ e1) := by
          rw [← hsig_613_2]
          apply deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨⟨p2 ^ e2, hn2⟩, ?_⟩))
          rw [hn2]
          exact lt_mul_of_one_lt_right (Nat.mul_pos (by norm_num) (pow_pos hp1.pos e1))
            (lt_of_lt_of_le hp2.one_lt (Nat.le_self_pow (Nat.ne_of_gt he_p2) p2))
        have hp1_big : 438266 ≤ p1 := by
          have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7515632892537 - 15031231488000)
            (deficient_lower_p hp1.pos he_p1 (by norm_num : 15031231488000 < 2 * 7515632892537) hdef1)
          have hv : 15031231488000 / (2 * 7515632892537 - 15031231488000) + 1 = 438266 := by norm_num
          omega
        have h1p : 438266 ≤ p1 ^ e1 := le_trans hp1_big (Nat.le_self_pow (Nat.ne_of_gt he_p1) p1)
        have h2p : 438268 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he_p2) p2)
        have hbig : 7515632892537 * 438266 * 438268 ≤ n := by
          rw [hn2]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1p) h2p
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    have hn_eq : n = 12260412549 * p1 ^ e1 * p2 ^ e2 := by
      rw [hn_raw, he2, he5, he6, pow_one, pow_one]; ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hp1 hp2 hp1_lo hp12 he_p1 he_p2 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox693_7cb_31_613_r2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.OddWeirdBox693_7cb_31_613_r2.main
