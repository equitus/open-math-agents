import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1`

Connective closing `closes [(3, 1, true), (7, 1, false), (11, 1, false), (13, 1, false), (19, 1, false), (23, 1, false)] 25 3 (10 ^ 21)`
given `H2` (`e1 = 1, e2 = 1, e3 = 1, e4 = 2, next = 151`).

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `3003 = 3 * 7 * 11 * 13`:** `BAD39039 = [2, 5, 6, 9, 26, 30]` (`H = 30`, `step = 2`,
   `U = 2342`, `77 * 3003 ≤ 100 * 2342`), lifted across `7^(e2-1)`, `11^(e3-1)`, `13^(e4-1)` via
   `ModCover(3003, 7) = [1, 3, 11, 13]`, `ModCover(3003, 11) = [1, 3, 7, 13]`, `ModCover(3003, 13) = [1, 3, 7, 11]`,
   and unconditionally across `19^e5`, `23^e6`, `p7^e7`, `p8^e8`.
2. **Immediate kills:**
   - `e4 = 1`: `7 ∣ 14 = sigma 1 13 ∣ s`, forcing `14 ≤ d8` and `7 ∣ E` (`E ∉ BAD39039`).
   - `e4 ≥ 2, e2 ≥ 3`: `3 * 7^3 * 11 * 13^2 * 19 * 23` is already abundant (`1,671,884,214 < 1,686,528,000`).
   - `e4 ≥ 2, e2 = 2`: `19 ∣ 57 = sigma 1 (7^2) ∣ s`, forcing `38 ≤ d8` and `19 ∣ E` (`E ∉ BAD39039`).
3. **Remaining `e2 = 1, e4 ≥ 2` cases:** Any `7 ∣ s8` is killed identically; otherwise `3 ∣ s8` is forced
   (since `e3 ≥ 4, e4 ≥ 4, e6 ≥ 4` with `p7 ≥ 29` exceeds `10^21`), giving `12 ∣ s8`. Delegating
   `(e3 = 1, e4 = 2, 151 ≤ p7)` to `hcov`, a single `decide +kernel` certificate across the
   33 surviving `(e3, e4, e5, e6)` tuples closes both `d8 ≥ 8` and `E ∉ {6, 30}`.
-/

namespace OMA.OddWeirdConn39039_19_23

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

def hasSmallFactor73 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0 || Nat.beq (p % 47) 0 || Nat.beq (p % 53) 0 ||
  Nat.beq (p % 59) 0 || Nat.beq (p % 61) 0 || Nat.beq (p % 67) 0 || Nat.beq (p % 71) 0 ||
  Nat.beq (p % 73) 0

def hasKill39039 (s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % 13) 0 ||
  Nat.beq (s % 19) 0 || Nat.beq (s % 23) 0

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
    checkB7Loop w6 s6 lo7 ub7 90 b7_0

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
     hasSmallFactor73 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow w5 s5 p6 6 p6 (p6 + 1)

def checkBoxB6 (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness of the checker -/

lemma hasSmallFactor73_false_of_prime {p : ℕ} (hp : p.Prime) (hp73 : 73 < p) :
    hasSmallFactor73 p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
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

lemma hasKill39039_false {s : ℕ}
    (h7 : s % 7 ≠ 0) (h11 : s % 11 ≠ 0) (h13 : s % 13 ≠ 0)
    (h19 : s % 19 ≠ 0) (h23 : s % 23 ≠ 0) :
    hasKill39039 s = false := by
  simp only [hasKill39039, beq_false h7, beq_false h11, beq_false h13,
    beq_false h19, beq_false h23, Bool.false_or]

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
    (hp7_73 : 73 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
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
  have hp7_chk := checkB7Loop_sound 90 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor73 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor73_false_of_prime hp7 hp7_73]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 5 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 5 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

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
    (hp6_73 : 73 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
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
      hasSmallFactor73 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor73_false_of_prime hp6 hp6_73]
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
    (hlo6_ge : 73 < lo6)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot7 : ¬ 7 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot11 : ¬ 11 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot13 : ¬ 13 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot19 : ¬ 19 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hnot23 : ¬ 23 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 w5 s5 lo6 ub6 p6 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hkill6 : hasKill39039 (powSum p6 e6) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
      (fun h0 => hnot23 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _))
  have hkill7 : hasKill39039 (powSum p7 e7) = false :=
    hasKill39039_false
      (fun h0 => hnot7 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot11 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot13 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot19 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
      (fun h0 => hnot23 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8
    hdef6 hlim hab hkill6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hchk_w6

/- ### Kernel certificates for `AB_39039_19_23_conn` -/

theorem ok_t1_2_1_1_0 : checkBoxB6 17060043 33730560 87 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 87 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 17060043 33730560 87 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_1_1_0 _ hr

theorem ok_t1_2_1_3_0 : checkBoxB6 9024762747 17877196800 104 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 104 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 9024762747 17877196800 104 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_1_3_0 _ hr

theorem ok_t1_2_1_4_0 : checkBoxB6 207569543181 411176931840 104 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 104 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 207569543181 411176931840 104 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_1_4_0 _ hr

theorem ok_t1_2_1_6_0 : checkBoxB6 109804288342749 217512630673920 104 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 104 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 109804288342749 217512630673920 104 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_1_6_0 _ hr

theorem ok_t1_2_2_1_0 : checkBoxB6 324140817 642567168 113 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 113 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 324140817 642567168 113 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_2_1_0 _ hr

theorem ok_t1_2_2_3_0 : checkBoxB6 171470492193 340560599040 144 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 144 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 171470492193 340560599040 144 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_2_3_0 _ hr

theorem ok_t1_2_2_4_0 : checkBoxB6 3943821320439 7832920551552 144 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 144 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 3943821320439 7832920551552 144 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_2_4_0 _ hr

theorem ok_t1_2_3_1_0 : checkBoxB6 6158675523 12210462720 115 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 115 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 6158675523 12210462720 115 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_3_1_0 _ hr

theorem ok_t1_2_3_3_0 : checkBoxB6 3257939351667 6471545241600 146 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 146 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 3257939351667 6471545241600 146 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_3_3_0 _ hr

theorem ok_t1_2_3_4_0 : checkBoxB6 74932605088341 148846049326080 147 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 147 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 74932605088341 148846049326080 147 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_3_4_0 _ hr

theorem ok_t1_2_4_1_0 : checkBoxB6 117014834937 232000478208 115 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 115 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 117014834937 232000478208 115 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_4_1_0 _ hr

theorem ok_t1_2_4_3_0 : checkBoxB6 61900847681673 122960253450240 147 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 147 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 61900847681673 122960253450240 147 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_4_3_0 _ hr

theorem ok_t1_2_6_1_0 : checkBoxB6 42242355412257 83752206363648 115 149 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_2_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 115 ≤ p6) (hub : p6 ≤ 149) :
    checkP6 42242355412257 83752206363648 115 149 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_2_6_1_0 _ hr

theorem ok_t1_4_1_1_0 : checkBoxB6 2883147267 5703045120 91 271 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_1_1_210 : checkBoxB6 2883147267 5703045120 91 271 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 91 ≤ p6) (hub : p6 ≤ 271) :
    checkP6 2883147267 5703045120 91 271 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_1_210 _ hr

theorem ok_t1_4_1_3_0 : checkBoxB6 1525184904243 3022613913600 109 327 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_1_3_210 : checkBoxB6 1525184904243 3022613913600 109 327 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 109 ≤ p6) (hub : p6 ≤ 327) :
    checkP6 1525184904243 3022613913600 109 327 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_3_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_3_210 _ hr

theorem ok_t1_4_1_4_0 : checkBoxB6 35079252797589 69520357639680 109 303 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_1_4_210 : checkBoxB6 35079252797589 69520357639680 109 303 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 109 ≤ p6) (hub : p6 ≤ 303) :
    checkP6 35079252797589 69520357639680 109 303 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_4_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_4_210 _ hr

theorem ok_t1_4_2_1_0 : checkBoxB6 54779798073 108643009536 119 356 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_2_1_210 : checkBoxB6 54779798073 108643009536 119 356 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 119 ≤ p6) (hub : p6 ≤ 356) :
    checkP6 54779798073 108643009536 119 356 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_1_210 _ hr

theorem ok_t1_4_2_3_0 : checkBoxB6 28978513180617 57580795054080 154 323 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_2_3_210 : checkBoxB6 28978513180617 57580795054080 154 323 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 154 ≤ p6) (hub : p6 ≤ 323) :
    checkP6 28978513180617 57580795054080 154 323 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_3_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_2_3_210 _ hr

theorem ok_t1_4_3_1_0 : checkBoxB6 1040816163387 2064502333440 121 362 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_3_1_210 : checkBoxB6 1040816163387 2064502333440 121 362 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 121 ≤ p6) (hub : p6 ≤ 362) :
    checkP6 1040816163387 2064502333440 121 362 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_3_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_3_1_210 _ hr

theorem ok_t1_4_4_1_0 : checkBoxB6 19775507104353 39225829487616 121 362 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_4_4_1_210 : checkBoxB6 19775507104353 39225829487616 121 362 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 121 ≤ p6) (hub : p6 ≤ 362) :
    checkP6 19775507104353 39225829487616 121 362 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_4_1_210 _ hr

theorem ok_t1_6_1_1_0 : checkBoxB6 487251888123 963817205760 91 271 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_6_1_1_210 : checkBoxB6 487251888123 963817205760 91 271 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 91 ≤ p6) (hub : p6 ≤ 271) :
    checkP6 487251888123 963817205760 91 271 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_1_210 _ hr

theorem ok_t1_6_1_3_0 : checkBoxB6 257756248817067 510823119052800 109 155 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 109 ≤ p6) (hub : p6 ≤ 155) :
    checkP6 257756248817067 510823119052800 109 155 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_3_0 _ hr

theorem ok_t1_6_2_1_0 : checkBoxB6 9257785874337 18360717769728 119 356 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_6_2_1_210 : checkBoxB6 9257785874337 18360717769728 119 356 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 119 ≤ p6) (hub : p6 ≤ 356) :
    checkP6 9257785874337 18360717769728 119 356 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_2_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_2_1_210 _ hr

theorem ok_t1_6_3_1_0 : checkBoxB6 175897931612403 348901828485120 121 176 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 121 ≤ p6) (hub : p6 ≤ 176) :
    checkP6 175897931612403 348901828485120 121 176 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_3_1_0 _ hr

theorem ok_t1_8_1_1_0 : checkBoxB6 82345569092787 162885110353920 91 227 0 MOD210_COP = true := by decide +kernel
theorem ok_t1_8_1_1_210 : checkBoxB6 82345569092787 162885110353920 91 227 210 MOD210_COP = true := by decide +kernel
lemma ok_t1_8_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 91 ≤ p6) (hub : p6 ≤ 227) :
    checkP6 82345569092787 162885110353920 91 227 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 ∨ p6 / 210 = 1 := by omega
  rcases hq with h|h
  · have hp_eq : 0 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_8_1_1_0 _ hr
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_8_1_1_210 _ hr

theorem ok_t3_2_1_1_210 : checkBoxB6 2064265203 4115128320 308 922 210 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_1_1_420 : checkBoxB6 2064265203 4115128320 308 922 420 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_1_1_630 : checkBoxB6 2064265203 4115128320 308 922 630 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_1_1_840 : checkBoxB6 2064265203 4115128320 308 922 840 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 308 ≤ p6) (hub : p6 ≤ 922) :
    checkP6 2064265203 4115128320 308 922 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 := by omega
  rcases hq with h|h|h|h
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_1_840 _ hr

theorem ok_t3_2_1_3_630 : checkBoxB6 1091996292387 2181018009600 734 969 630 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_1_3_840 : checkBoxB6 1091996292387 2181018009600 734 969 840 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 734 ≤ p6) (hub : p6 ≤ 969) :
    checkP6 1091996292387 2181018009600 734 969 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 3 ∨ p6 / 210 = 4 := by omega
  rcases hq with h|h
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_3_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_3_840 _ hr

theorem ok_t3_2_2_1_1470 : checkBoxB6 39221038857 78393194496 1604 2941 1470 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_1680 : checkBoxB6 39221038857 78393194496 1604 2941 1680 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_1890 : checkBoxB6 39221038857 78393194496 1604 2941 1890 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_2100 : checkBoxB6 39221038857 78393194496 1604 2941 2100 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_2310 : checkBoxB6 39221038857 78393194496 1604 2941 2310 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_2520 : checkBoxB6 39221038857 78393194496 1604 2941 2520 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_2730 : checkBoxB6 39221038857 78393194496 1604 2941 2730 MOD210_COP = true := by decide +kernel
theorem ok_t3_2_2_1_2940 : checkBoxB6 39221038857 78393194496 1604 2941 2940 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 1604 ≤ p6) (hub : p6 ≤ 2941) :
    checkP6 39221038857 78393194496 1604 2941 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 7 ∨ p6 / 210 = 8 ∨ p6 / 210 = 9 ∨ p6 / 210 = 10 ∨ p6 / 210 = 11 ∨ p6 / 210 = 12 ∨ p6 / 210 = 13 ∨ p6 / 210 = 14 := by omega
  rcases hq with h|h|h|h|h|h|h|h
  · have hp_eq : 1470 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_1470 _ hr
  · have hp_eq : 1680 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_1680 _ hr
  · have hp_eq : 1890 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_1890 _ hr
  · have hp_eq : 2100 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_2100 _ hr
  · have hp_eq : 2310 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_2310 _ hr
  · have hp_eq : 2520 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_2520 _ hr
  · have hp_eq : 2730 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_2730 _ hr
  · have hp_eq : 2940 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_2_1_2940 _ hr

theorem ok_t3_4_1_1_210 : checkBoxB6 348860819307 695771504640 357 1071 210 MOD210_COP = true := by decide +kernel
theorem ok_t3_4_1_1_420 : checkBoxB6 348860819307 695771504640 357 1071 420 MOD210_COP = true := by decide +kernel
theorem ok_t3_4_1_1_630 : checkBoxB6 348860819307 695771504640 357 1071 630 MOD210_COP = true := by decide +kernel
theorem ok_t3_4_1_1_840 : checkBoxB6 348860819307 695771504640 357 1071 840 MOD210_COP = true := by decide +kernel
theorem ok_t3_4_1_1_1050 : checkBoxB6 348860819307 695771504640 357 1071 1050 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 357 ≤ p6) (hub : p6 ≤ 1071) :
    checkP6 348860819307 695771504640 357 1071 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 ∨ p6 / 210 = 5 := by omega
  rcases hq with h|h|h|h|h
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_840 _ hr
  · have hp_eq : 1050 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_1_1050 _ hr

theorem ok_t4_2_1_1_210 : checkBoxB6 22706917233 45269222400 314 940 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_2_1_1_420 : checkBoxB6 22706917233 45269222400 314 940 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_2_1_1_630 : checkBoxB6 22706917233 45269222400 314 940 630 MOD210_COP = true := by decide +kernel
theorem ok_t4_2_1_1_840 : checkBoxB6 22706917233 45269222400 314 940 840 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 314 ≤ p6) (hub : p6 ≤ 940) :
    checkP6 22706917233 45269222400 314 940 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 ∨ p6 / 210 = 4 := by omega
  rcases hq with h|h|h|h
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_1_630 _ hr
  · have hp_eq : 840 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_1_840 _ hr

theorem ok_t4_4_1_1_210 : checkBoxB6 3837469012377 7653961804800 365 636 210 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1_420 : checkBoxB6 3837469012377 7653961804800 365 636 420 MOD210_COP = true := by decide +kernel
theorem ok_t4_4_1_1_630 : checkBoxB6 3837469012377 7653961804800 365 636 630 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 365 ≤ p6) (hub : p6 ≤ 636) :
    checkP6 3837469012377 7653961804800 365 636 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 := by omega
  rcases hq with h|h|h
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_1_630 _ hr

theorem ok_t6_2_1_1_210 : checkBoxB6 2747536985193 5477609640960 314 711 210 MOD210_COP = true := by decide +kernel
theorem ok_t6_2_1_1_420 : checkBoxB6 2747536985193 5477609640960 314 711 420 MOD210_COP = true := by decide +kernel
theorem ok_t6_2_1_1_630 : checkBoxB6 2747536985193 5477609640960 314 711 630 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 314 ≤ p6) (hub : p6 ≤ 711) :
    checkP6 2747536985193 5477609640960 314 711 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 1 ∨ p6 / 210 = 2 ∨ p6 / 210 = 3 := by omega
  rcases hq with h|h|h
  · have hp_eq : 210 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_1_210 _ hr
  · have hp_eq : 420 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_1_420 _ hr
  · have hp_eq : 630 + p6 % 210 = p6 := by omega
    rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_1_630 _ hr

theorem ok_t7_2_1_1_210 : checkBoxB6 30222906837123 60253708861440 314 319 210 MOD210_COP = true := by decide +kernel
lemma ok_t7_2_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 314 ≤ p6) (hub : p6 ≤ 319) :
    checkP6 30222906837123 60253708861440 314 319 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 210 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_2_1_1_210 _ hr


lemma split_e3 {e3 : ℕ} (hlo : 1 ≤ e3) (hhi : ¬ 10 ≤ e3) (h2 : e3 ≠ 2) (h5 : e3 ≠ 5) (h8 : e3 ≠ 8) :
    e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := by
  have hlt : e3 < 10 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_e4 {e4 : ℕ} (hlo : 2 ≤ e4) (hhi : ¬ 11 ≤ e4) (h3 : e4 ≠ 3) (h5 : e4 ≠ 5) (h7 : e4 ≠ 7) (h9 : e4 ≠ 9) (h10 : e4 ≠ 10) :
    e4 = 2 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := by
  have hlt : e4 < 11 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | exact absurd rfl h3 | exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h9 | exact absurd rfl h10 | decide

lemma split_e5 {e5 : ℕ} (hlo : 1 ≤ e5) (hhi : ¬ 9 ≤ e5) (h5 : e5 ≠ 5) :
    e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8 := by
  have hlt : e5 < 9 := Nat.lt_of_not_le hhi
  interval_cases e5 <;> first | exact absurd rfl h5 | decide

lemma split_e6 {e6 : ℕ} (hlo : 1 ≤ e6) (hhi : ¬ 8 ≤ e6) (h2 : e6 ≠ 2) (h5 : e6 ≠ 5) :
    e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7 := by
  have hlt : e6 < 8 := Nat.lt_of_not_le hhi
  interval_cases e6 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | decide

lemma check_p_1_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hnot_del : p7 ≤ 149)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 1 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 17060043 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 33730560 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 87 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 17060043 - 33730560)
          (deficient_lower_p hp7.pos he7 (by norm_num : 33730560 < 2 * 17060043) hdef7)
        have hval : 33730560 / (2 * 17060043 - 33730560) + 1 = 87 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 17060043) (s5 := 33730560) (lo6 := 87) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_1_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 9024762747 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 1 * powSum 23 3 = 17877196800 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 104 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 9024762747 - 17877196800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 17877196800 < 2 * 9024762747) hdef7)
        have hval : 17877196800 / (2 * 9024762747 - 17877196800) + 1 = 104 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 9024762747) (s5 := 17877196800) (lo6 := 104) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_1_3_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 207569543181 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 1 * powSum 23 4 = 411176931840 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 104 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 207569543181 - 411176931840)
          (deficient_lower_p hp7.pos he7 (by norm_num : 411176931840 < 2 * 207569543181) hdef7)
        have hval : 411176931840 / (2 * 207569543181 - 411176931840) + 1 = 104 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 207569543181) (s5 := 411176931840) (lo6 := 104) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_1_4_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 109804288342749 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 1 * powSum 23 6 = 217512630673920 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 104 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 109804288342749 - 217512630673920)
          (deficient_lower_p hp7.pos he7 (by norm_num : 217512630673920 < 2 * 109804288342749) hdef7)
        have hval : 217512630673920 / (2 * 109804288342749 - 217512630673920) + 1 = 104 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 109804288342749) (s5 := 217512630673920) (lo6 := 104) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_1_6_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 2525498631883227 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 1 * powSum 23 7 = 5002790506905600 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 104 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2525498631883227 - 5002790506905600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 5002790506905600 < 2 * 2525498631883227) hdef7)
        have hval : 5002790506905600 / (2 * 2525498631883227 - 5002790506905600) + 1 = 104 := by norm_num
        omega
      have h7 : 104 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 106 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 108 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2525498631883227 * 104 * 106 * 108 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2525498631883227 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1 = 324140817 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 2 * powSum 23 1 = 642567168 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 113 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 324140817 - 642567168)
          (deficient_lower_p hp7.pos he7 (by norm_num : 642567168 < 2 * 324140817) hdef7)
        have hval : 642567168 / (2 * 324140817 - 642567168) + 1 = 113 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 324140817) (s5 := 642567168) (lo6 := 113) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_2_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 23 ^ 3 = 171470492193 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 2 * powSum 23 3 = 340560599040 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 144 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 171470492193 - 340560599040)
          (deficient_lower_p hp7.pos he7 (by norm_num : 340560599040 < 2 * 171470492193) hdef7)
        have hval : 340560599040 / (2 * 171470492193 - 340560599040) + 1 = 144 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 171470492193) (s5 := 340560599040) (lo6 := 144) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_2_3_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 23 ^ 4 = 3943821320439 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 2 * powSum 23 4 = 7832920551552 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 144 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3943821320439 - 7832920551552)
          (deficient_lower_p hp7.pos he7 (by norm_num : 7832920551552 < 2 * 3943821320439) hdef7)
        have hval : 7832920551552 / (2 * 3943821320439 - 7832920551552) + 1 = 144 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 3943821320439) (s5 := 7832920551552) (lo6 := 144) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_2_4_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 23 ^ 6 = 2086281478512231 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 2 * powSum 23 6 = 4143615614338176 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 144 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2086281478512231 - 4143615614338176)
          (deficient_lower_p hp7.pos he7 (by norm_num : 4143615614338176 < 2 * 2086281478512231) hdef7)
        have hval : 4143615614338176 / (2 * 2086281478512231 - 4143615614338176) + 1 = 144 := by norm_num
        omega
      have h7 : 144 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 146 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 148 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2086281478512231 * 144 * 146 * 148 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2086281478512231 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 47984474005781313 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 2 * 23 ^ 7 = 47984474005781313 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 23 ^ 1 = 6158675523 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 3 * powSum 23 1 = 12210462720 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 115 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6158675523 - 12210462720)
          (deficient_lower_p hp7.pos he7 (by norm_num : 12210462720 < 2 * 6158675523) hdef7)
        have hval : 12210462720 / (2 * 6158675523 - 12210462720) + 1 = 115 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 6158675523) (s5 := 12210462720) (lo6 := 115) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_3_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 23 ^ 3 = 3257939351667 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 3 * powSum 23 3 = 6471545241600 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 146 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3257939351667 - 6471545241600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 6471545241600 < 2 * 3257939351667) hdef7)
        have hval : 6471545241600 / (2 * 3257939351667 - 6471545241600) + 1 = 146 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 3257939351667) (s5 := 6471545241600) (lo6 := 146) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_3_3_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 23 ^ 4 = 74932605088341 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 3 * powSum 23 4 = 148846049326080 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 147 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 74932605088341 - 148846049326080)
          (deficient_lower_p hp7.pos he7 (by norm_num : 148846049326080 < 2 * 74932605088341) hdef7)
        have hval : 148846049326080 / (2 * 74932605088341 - 148846049326080) + 1 = 147 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 74932605088341) (s5 := 148846049326080) (lo6 := 147) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_3_4_p6 hp7 hlo hub)
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 39639348091732389 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 23 ^ 6 = 39639348091732389 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 911705006109844947 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 3 * 23 ^ 7 = 911705006109844947 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 23 ^ 1 = 117014834937 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 4 * powSum 23 1 = 232000478208 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 115 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 117014834937 - 232000478208)
          (deficient_lower_p hp7.pos he7 (by norm_num : 232000478208 < 2 * 117014834937) hdef7)
        have hval : 232000478208 / (2 * 117014834937 - 232000478208) + 1 = 115 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 117014834937) (s5 := 232000478208) (lo6 := 115) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_4_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 23 ^ 3 = 61900847681673 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 4 * powSum 23 3 = 122960253450240 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 147 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 61900847681673 - 122960253450240)
          (deficient_lower_p hp7.pos he7 (by norm_num : 122960253450240 < 2 * 61900847681673) hdef7)
        have hval : 122960253450240 / (2 * 61900847681673 - 122960253450240) + 1 = 147 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 61900847681673) (s5 := 122960253450240) (lo6 := 147) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_4_3_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 23 ^ 4 = 1423719496678479 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 4 * powSum 23 4 = 2828095496042112 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 147 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1423719496678479 - 2828095496042112)
          (deficient_lower_p hp7.pos he7 (by norm_num : 2828095496042112 < 2 * 1423719496678479) hdef7)
        have hval : 2828095496042112 / (2 * 1423719496678479 - 2828095496042112) + 1 = 147 := by norm_num
        omega
      have h7 : 147 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 149 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 151 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1423719496678479 * 147 * 149 * 151 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1423719496678479 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 753147613742915391 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 23 ^ 6 = 753147613742915391 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 17322395116087053993 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 4 * 23 ^ 7 = 17322395116087053993 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 23 ^ 1 = 42242355412257 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 6 * powSum 23 1 = 83752206363648 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 115 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 42242355412257 - 83752206363648)
          (deficient_lower_p hp7.pos he7 (by norm_num : 83752206363648 < 2 * 42242355412257) hdef7)
        have hval : 83752206363648 / (2 * 42242355412257 - 83752206363648) + 1 = 115 := by norm_num
        omega
      have hub7 : p7 ≤ 149 := hnot_del
      exact get_checkW7_case (w5 := 42242355412257) (s5 := 83752206363648) (lo6 := 115) (ub6 := 149)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_2_6_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 23 ^ 3 = 22346206013083953 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 6 * powSum 23 3 = 44388669372733440 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 147 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 22346206013083953 - 44388669372733440)
          (deficient_lower_p hp7.pos he7 (by norm_num : 44388669372733440 < 2 * 22346206013083953) hdef7)
        have hval : 44388669372733440 / (2 * 22346206013083953 - 44388669372733440) + 1 = 147 := by norm_num
        omega
      have h7 : 147 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 149 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 151 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 22346206013083953 * 147 * 149 * 151 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 22346206013083953 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 513962738300930919 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 23 ^ 4 = 513962738300930919 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 271886288561192456151 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 23 ^ 6 = 271886288561192456151 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6253384636907426491473 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 6 * 23 ^ 7 = 6253384636907426491473 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 23 ^ 1 = 802604752832883 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 7 * powSum 23 1 = 1591291922595840 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 115 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 802604752832883 - 1591291922595840)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1591291922595840 < 2 * 802604752832883) hdef7)
        have hval : 1591291922595840 / (2 * 802604752832883 - 1591291922595840) + 1 = 115 := by norm_num
        omega
      have h7 : 115 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 117 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 119 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 802604752832883 * 115 * 117 * 119 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 802604752832883 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 424577914248595107 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 23 ^ 3 = 424577914248595107 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 9765292027717687461 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 23 ^ 4 = 9765292027717687461 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5165839482662656666869 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 23 ^ 6 = 5165839482662656666869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 118814308101241103337987 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 7 * 23 ^ 7 = 118814308101241103337987 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 8 * 23 ^ 1 = 15249490303824777 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 2 * powSum 19 8 * powSum 23 1 = 30234546531007488 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 115 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 15249490303824777 - 30234546531007488)
          (deficient_lower_p hp7.pos he7 (by norm_num : 30234546531007488 < 2 * 15249490303824777) hdef7)
        have hval : 30234546531007488 / (2 * 15249490303824777 - 30234546531007488) + 1 = 115 := by norm_num
        omega
      have h7 : 115 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 117 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 119 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 15249490303824777 * 115 * 117 * 119 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15249490303824777 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8066980370723307033 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 8 * 23 ^ 3 = 8066980370723307033 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 185540548526636061759 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 8 * 23 ^ 4 = 185540548526636061759 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 98150950170590476670511 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 8 * 23 ^ 6 = 98150950170590476670511 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2257471853923580963421753 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 2 * 19 ^ 8 * 23 ^ 7 = 2257471853923580963421753 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_1_4 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 1 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 * 23 ^ 1 = 2883147267 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 1 * powSum 23 1 = 5703045120 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 91 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2883147267 - 5703045120)
          (deficient_lower_p hp7.pos he7 (by norm_num : 5703045120 < 2 * 2883147267) hdef7)
        have hval : 5703045120 / (2 * 2883147267 - 5703045120) + 1 = 91 := by norm_num
        omega
      have hub7 : p7 ≤ 271 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 5703045120 < 2 * 2883147267) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2883147267) (s5 := 5703045120) (lo6 := 91) (ub6 := 271)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_1_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 * 23 ^ 3 = 1525184904243 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 1 * powSum 23 3 = 3022613913600 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 109 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1525184904243 - 3022613913600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 3022613913600 < 2 * 1525184904243) hdef7)
        have hval : 3022613913600 / (2 * 1525184904243 - 3022613913600) + 1 = 109 := by norm_num
        omega
      have hub7 : p7 ≤ 327 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 3022613913600 < 2 * 1525184904243) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1525184904243) (s5 := 3022613913600) (lo6 := 109) (ub6 := 327)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_1_3_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 * 23 ^ 4 = 35079252797589 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 1 * powSum 23 4 = 69520357639680 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 109 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 35079252797589 - 69520357639680)
          (deficient_lower_p hp7.pos he7 (by norm_num : 69520357639680 < 2 * 35079252797589) hdef7)
        have hval : 69520357639680 / (2 * 35079252797589 - 69520357639680) + 1 = 109 := by norm_num
        omega
      have hub7 : p7 ≤ 303 := by
        by_contra hgt
        have h7 : 304 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 306 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 308 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 35079252797589 * 304 * 306 * 308 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35079252797589 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 35079252797589) (s5 := 69520357639680) (lo6 := 109) (ub6 := 303)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_1_4_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 * 23 ^ 6 = 18556924729924581 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 1 * powSum 23 6 = 36776274894435840 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 109 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 18556924729924581 - 36776274894435840)
          (deficient_lower_p hp7.pos he7 (by norm_num : 36776274894435840 < 2 * 18556924729924581) hdef7)
        have hval : 36776274894435840 / (2 * 18556924729924581 - 36776274894435840) + 1 = 109 := by norm_num
        omega
      have h7 : 109 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 111 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 113 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 18556924729924581 * 109 * 111 * 113 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18556924729924581 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 426809268788265363 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 1 * 23 ^ 7 = 426809268788265363 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 * 23 ^ 1 = 54779798073 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 2 * powSum 23 1 = 108643009536 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 119 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 54779798073 - 108643009536)
          (deficient_lower_p hp7.pos he7 (by norm_num : 108643009536 < 2 * 54779798073) hdef7)
        have hval : 108643009536 / (2 * 54779798073 - 108643009536) + 1 = 119 := by norm_num
        omega
      have hub7 : p7 ≤ 356 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 108643009536 < 2 * 54779798073) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 54779798073) (s5 := 108643009536) (lo6 := 119) (ub6 := 356)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_2_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 * 23 ^ 3 = 28978513180617 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 2 * powSum 23 3 = 57580795054080 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 154 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 28978513180617 - 57580795054080)
          (deficient_lower_p hp7.pos he7 (by norm_num : 57580795054080 < 2 * 28978513180617) hdef7)
        have hval : 57580795054080 / (2 * 28978513180617 - 57580795054080) + 1 = 154 := by norm_num
        omega
      have hub7 : p7 ≤ 323 := by
        by_contra hgt
        have h7 : 324 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 326 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 328 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 28978513180617 * 324 * 326 * 328 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 28978513180617 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 28978513180617) (s5 := 57580795054080) (lo6 := 154) (ub6 := 323)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_2_3_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 * 23 ^ 4 = 666505803154191 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 2 * powSum 23 4 = 1324362813035904 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 154 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 666505803154191 - 1324362813035904)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1324362813035904 < 2 * 666505803154191) hdef7)
        have hval : 1324362813035904 / (2 * 666505803154191 - 1324362813035904) + 1 = 154 := by norm_num
        omega
      have h7 : 154 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 156 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 158 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 666505803154191 * 154 * 156 * 158 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 666505803154191 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 352581569868567039 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 * 23 ^ 6 = 352581569868567039 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8109376106977041897 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 2 * 23 ^ 7 = 8109376106977041897 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 * 23 ^ 1 = 1040816163387 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 3 * powSum 23 1 = 2064502333440 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1040816163387 - 2064502333440)
          (deficient_lower_p hp7.pos he7 (by norm_num : 2064502333440 < 2 * 1040816163387) hdef7)
        have hval : 2064502333440 / (2 * 1040816163387 - 2064502333440) + 1 = 121 := by norm_num
        omega
      have hub7 : p7 ≤ 362 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 2064502333440 < 2 * 1040816163387) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 1040816163387) (s5 := 2064502333440) (lo6 := 121) (ub6 := 362)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_3_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 * 23 ^ 3 = 550591750431723 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 3 * powSum 23 3 = 1094186236723200 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 157 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 550591750431723 - 1094186236723200)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1094186236723200 < 2 * 550591750431723) hdef7)
        have hval : 1094186236723200 / (2 * 550591750431723 - 1094186236723200) + 1 = 157 := by norm_num
        omega
      have h7 : 157 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 159 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 161 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 550591750431723 * 157 * 159 * 161 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 550591750431723 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 * 23 ^ 4 = 12663610259929629 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 3 * powSum 23 4 = 25166369465564160 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 157 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12663610259929629 - 25166369465564160)
          (deficient_lower_p hp7.pos he7 (by norm_num : 25166369465564160 < 2 * 12663610259929629) hdef7)
        have hval : 25166369465564160 / (2 * 12663610259929629 - 25166369465564160) + 1 = 157 := by norm_num
        omega
      have h7 : 157 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 159 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 161 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 12663610259929629 * 157 * 159 * 161 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12663610259929629 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6699049827502773741 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 * 23 ^ 6 = 6699049827502773741 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 154078146032563796043 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 3 * 23 ^ 7 = 154078146032563796043 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 * 23 ^ 1 = 19775507104353 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 4 * powSum 23 1 = 39225829487616 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 19775507104353 - 39225829487616)
          (deficient_lower_p hp7.pos he7 (by norm_num : 39225829487616 < 2 * 19775507104353) hdef7)
        have hval : 39225829487616 / (2 * 19775507104353 - 39225829487616) + 1 = 121 := by norm_num
        omega
      have hub7 : p7 ≤ 362 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 39225829487616 < 2 * 19775507104353) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 19775507104353) (s5 := 39225829487616) (lo6 := 121) (ub6 := 362)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_4_4_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 * 23 ^ 3 = 10461243258202737 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 4 * powSum 23 3 = 20789689628436480 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 157 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 10461243258202737 - 20789689628436480)
          (deficient_lower_p hp7.pos he7 (by norm_num : 20789689628436480 < 2 * 10461243258202737) hdef7)
        have hval : 20789689628436480 / (2 * 10461243258202737 - 20789689628436480) + 1 = 157 := by norm_num
        omega
      have h7 : 157 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 159 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 161 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 10461243258202737 * 157 * 159 * 161 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10461243258202737 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 240608594938662951 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 * 23 ^ 4 = 240608594938662951 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 127281946722552701079 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 * 23 ^ 6 = 127281946722552701079 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2927484774618712124817 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 4 * 23 ^ 7 = 2927484774618712124817 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 * 23 ^ 1 = 7138958064671433 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 4 * powSum 19 6 * powSum 23 1 = 14160530148074496 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 7138958064671433 - 14160530148074496)
          (deficient_lower_p hp7.pos he7 (by norm_num : 14160530148074496 < 2 * 7138958064671433) hdef7)
        have hval : 14160530148074496 / (2 * 7138958064671433 - 14160530148074496) + 1 = 121 := by norm_num
        omega
      have h7 : 121 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 123 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 125 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 7138958064671433 * 121 * 123 * 125 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7138958064671433 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3776508816211188057 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 * 23 ^ 3 = 3776508816211188057 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 86859702772857325311 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 * 23 ^ 4 = 86859702772857325311 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 45948782766841525089519 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 * 23 ^ 6 = 45948782766841525089519 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1056822003637355077058937 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 6 * 23 ^ 7 = 1056822003637355077058937 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 135640203228757227 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 135640203228757227 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 135640203228757227 = 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 2577163861346387313 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 2577163861346387313 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 2577163861346387313 = 3 * 7 * 11 ^ 1 * 13 ^ 4 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_1_6 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 1 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 * 23 ^ 1 = 487251888123 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 1 * powSum 23 1 = 963817205760 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 91 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 487251888123 - 963817205760)
          (deficient_lower_p hp7.pos he7 (by norm_num : 963817205760 < 2 * 487251888123) hdef7)
        have hval : 963817205760 / (2 * 487251888123 - 963817205760) + 1 = 91 := by norm_num
        omega
      have hub7 : p7 ≤ 271 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 963817205760 < 2 * 487251888123) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 487251888123) (s5 := 963817205760) (lo6 := 91) (ub6 := 271)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_6_1_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 * 23 ^ 3 = 257756248817067 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 1 * powSum 23 3 = 510823119052800 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 109 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 257756248817067 - 510823119052800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 510823119052800 < 2 * 257756248817067) hdef7)
        have hval : 510823119052800 / (2 * 257756248817067 - 510823119052800) + 1 = 109 := by norm_num
        omega
      have hub7 : p7 ≤ 155 := by
        by_contra hgt
        have h7 : 156 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 158 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 160 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 257756248817067 * 156 * 158 * 160 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 257756248817067 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 257756248817067) (s5 := 510823119052800) (lo6 := 109) (ub6 := 155)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_6_1_3_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 * 23 ^ 4 = 5928393722792541 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 1 * powSum 23 4 = 11748971897264640 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 109 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5928393722792541 - 11748971897264640)
          (deficient_lower_p hp7.pos he7 (by norm_num : 11748971897264640 < 2 * 5928393722792541) hdef7)
        have hval : 11748971897264640 / (2 * 5928393722792541 - 11748971897264640) + 1 = 109 := by norm_num
        omega
      have h7 : 109 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 111 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 113 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5928393722792541 * 109 * 111 * 113 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5928393722792541 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3136120279357254189 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 * 23 ^ 6 = 3136120279357254189 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 72130766425216846347 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 1 * 23 ^ 7 = 72130766425216846347 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 * 23 ^ 1 = 9257785874337 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 2 * powSum 23 1 = 18360717769728 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 119 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 9257785874337 - 18360717769728)
          (deficient_lower_p hp7.pos he7 (by norm_num : 18360717769728 < 2 * 9257785874337) hdef7)
        have hval : 18360717769728 / (2 * 9257785874337 - 18360717769728) + 1 = 119 := by norm_num
        omega
      have hub7 : p7 ≤ 356 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 18360717769728 < 2 * 9257785874337) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 9257785874337) (s5 := 18360717769728) (lo6 := 119) (ub6 := 356)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_6_2_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 * 23 ^ 3 = 4897368727524273 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 2 * powSum 23 3 = 9731180417955840 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 154 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4897368727524273 - 9731180417955840)
          (deficient_lower_p hp7.pos he7 (by norm_num : 9731180417955840 < 2 * 4897368727524273) hdef7)
        have hval : 9731180417955840 / (2 * 4897368727524273 - 9731180417955840) + 1 = 154 := by norm_num
        omega
      have h7 : 154 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 156 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 158 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4897368727524273 * 154 * 156 * 158 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4897368727524273 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 112639480733058279 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 * 23 ^ 4 = 112639480733058279 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 59586285307787829591 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 * 23 ^ 6 = 59586285307787829591 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1370484562079120080593 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 2 * 23 ^ 7 = 1370484562079120080593 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 * 23 ^ 1 = 175897931612403 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 3 * powSum 23 1 = 348901828485120 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 175897931612403 - 348901828485120)
          (deficient_lower_p hp7.pos he7 (by norm_num : 348901828485120 < 2 * 175897931612403) hdef7)
        have hval : 348901828485120 / (2 * 175897931612403 - 348901828485120) + 1 = 121 := by norm_num
        omega
      have hub7 : p7 ≤ 176 := by
        by_contra hgt
        have h7 : 177 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 179 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 181 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 175897931612403 * 177 * 179 * 181 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 175897931612403 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 175897931612403) (s5 := 348901828485120) (lo6 := 121) (ub6 := 176)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_6_3_1_p6 hp7 hlo hub)
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 93050005822961187 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 * 23 ^ 3 = 93050005822961187 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2140150133928107301 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 * 23 ^ 4 = 2140150133928107301 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1132139420847968762229 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 * 23 ^ 6 = 1132139420847968762229 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 26039206679503281531267 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 3 * 23 ^ 7 = 26039206679503281531267 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 * 23 ^ 1 = 3342060700635657 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 6 * powSum 19 4 * powSum 23 1 = 6629182932077568 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3342060700635657 - 6629182932077568)
          (deficient_lower_p hp7.pos he7 (by norm_num : 6629182932077568 < 2 * 3342060700635657) hdef7)
        have hval : 6629182932077568 / (2 * 3342060700635657 - 6629182932077568) + 1 = 121 := by norm_num
        omega
      have h7 : 121 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 123 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 125 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3342060700635657 * 121 * 123 * 125 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3342060700635657 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1767950110636262553 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 * 23 ^ 3 = 1767950110636262553 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 40662852544634038719 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 * 23 ^ 4 = 40662852544634038719 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 21510648996111406482351 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 * 23 ^ 6 = 21510648996111406482351 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 494744926910562349094073 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 4 * 23 ^ 7 = 494744926910562349094073 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1206483912929472177 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1206483912929472177 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 1206483912929472177 = 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 22923194345659971363 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 22923194345659971363 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 22923194345659971363 = 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 435540692567539455897 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 435540692567539455897 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 435540692567539455897 = 3 * 7 * 11 ^ 1 * 13 ^ 6 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_1_8 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 1 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 * 23 ^ 1 = 82345569092787 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 8 * powSum 19 1 * powSum 23 1 = 162885110353920 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 91 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 82345569092787 - 162885110353920)
          (deficient_lower_p hp7.pos he7 (by norm_num : 162885110353920 < 2 * 82345569092787) hdef7)
        have hval : 162885110353920 / (2 * 82345569092787 - 162885110353920) + 1 = 91 := by norm_num
        omega
      have hub7 : p7 ≤ 227 := by
        by_contra hgt
        have h7 : 228 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 230 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 232 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 82345569092787 * 228 * 230 * 232 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 82345569092787 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 82345569092787) (s5 := 162885110353920) (lo6 := 91) (ub6 := 227)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t1_8_1_1_p6 hp7 hlo hub)
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 43560806050084323 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 * 23 ^ 3 = 43560806050084323 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1001898539151939429 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 * 23 ^ 4 = 1001898539151939429 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 530004327211375957941 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 * 23 ^ 6 = 530004327211375957941 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 12190099525861647032643 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 1 * 23 ^ 7 = 12190099525861647032643 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 * 23 ^ 1 = 1564565812762953 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 8 * powSum 19 2 * powSum 23 1 = 3102961352242176 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 119 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1564565812762953 - 3102961352242176)
          (deficient_lower_p hp7.pos he7 (by norm_num : 3102961352242176 < 2 * 1564565812762953) hdef7)
        have hval : 3102961352242176 / (2 * 1564565812762953 - 3102961352242176) + 1 = 119 := by norm_num
        omega
      have h7 : 119 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 121 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 123 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1564565812762953 * 119 * 121 * 123 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1564565812762953 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 827655314951602137 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 * 23 ^ 3 = 827655314951602137 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 19036072243886849151 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 * 23 ^ 4 = 19036072243886849151 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 10070082217016143200879 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 * 23 ^ 6 = 10070082217016143200879 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 231611890991371293620217 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 2 * 23 ^ 7 = 231611890991371293620217 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 * 23 ^ 1 = 29726750442496107 := by norm_num
      have hs : 32 * powSum 11 1 * powSum 13 8 * powSum 19 3 * powSum 23 1 = 58964409948119040 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 121 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 29726750442496107 - 58964409948119040)
          (deficient_lower_p hp7.pos he7 (by norm_num : 58964409948119040 < 2 * 29726750442496107) hdef7)
        have hval : 58964409948119040 / (2 * 29726750442496107 - 58964409948119040) + 1 = 121 := by norm_num
        omega
      have h7 : 121 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 123 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 125 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 29726750442496107 * 121 * 123 * 125 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 29726750442496107 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 15725450984080440603 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 * 23 ^ 3 = 15725450984080440603 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 361685372633850133869 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 * 23 ^ 4 = 361685372633850133869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 191331562123306720816701 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 * 23 ^ 6 = 191331562123306720816701 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4400625928836054578784123 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 3 * 23 ^ 7 = 4400625928836054578784123 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 564808258407426033 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 564808258407426033 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 564808258407426033 = 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 203895781285080797913 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 203895781285080797913 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 203895781285080797913 = 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3874019844416535160347 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 3874019844416535160347 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 3874019844416535160347 = 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 73606377043914168046593 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 73606377043914168046593 ≤ 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 73606377043914168046593 = 3 * 7 * 11 ^ 1 * 13 ^ 8 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 3 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 2064265203 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 4115128320 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 308 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2064265203 - 4115128320)
          (deficient_lower_p hp7.pos he7 (by norm_num : 4115128320 < 2 * 2064265203) hdef7)
        have hval : 4115128320 / (2 * 2064265203 - 4115128320) + 1 = 308 := by norm_num
        omega
      have hub7 : p7 ≤ 922 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 4115128320 < 2 * 2064265203) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 2064265203) (s5 := 4115128320) (lo6 := 308) (ub6 := 922)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t3_2_1_1_p6 hp7 hlo hub)
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 1091996292387 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 1 * powSum 23 3 = 2181018009600 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 734 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1091996292387 - 2181018009600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 2181018009600 < 2 * 1091996292387) hdef7)
        have hval : 2181018009600 / (2 * 1091996292387 - 2181018009600) + 1 = 734 := by norm_num
        omega
      have hub7 : p7 ≤ 969 := by
        by_contra hgt
        have h7 : 970 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 972 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 974 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 1091996292387 * 970 * 972 * 974 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1091996292387 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 1091996292387) (s5 := 2181018009600) (lo6 := 734) (ub6 := 969)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t3_2_1_3_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 25115914724901 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 1 * powSum 23 4 = 50163585684480 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 736 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 25115914724901 - 50163585684480)
          (deficient_lower_p hp7.pos he7 (by norm_num : 50163585684480 < 2 * 25115914724901) hdef7)
        have hval : 50163585684480 / (2 * 25115914724901 - 50163585684480) + 1 = 736 := by norm_num
        omega
      have h7 : 736 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 738 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 740 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 25115914724901 * 736 * 738 * 740 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 25115914724901 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 13286318889472629 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 1 * powSum 23 6 = 26536540942218240 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 736 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 13286318889472629 - 26536540942218240)
          (deficient_lower_p hp7.pos he7 (by norm_num : 26536540942218240 < 2 * 13286318889472629) hdef7)
        have hval : 26536540942218240 / (2 * 13286318889472629 - 26536540942218240) + 1 = 736 := by norm_num
        omega
      have h7 : 736 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 738 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 740 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 13286318889472629 * 736 * 738 * 740 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 13286318889472629 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 305585334457870467 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 305585334457870467 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1 = 39221038857 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 2 * powSum 23 1 = 78393194496 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 1604 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 39221038857 - 78393194496)
          (deficient_lower_p hp7.pos he7 (by norm_num : 78393194496 < 2 * 39221038857) hdef7)
        have hval : 78393194496 / (2 * 39221038857 - 78393194496) + 1 = 1604 := by norm_num
        omega
      have hub7 : p7 ≤ 2941 := by
        by_contra hgt
        have h7 : 2942 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 2944 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 2946 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 39221038857 * 2942 * 2944 * 2946 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 39221038857 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 39221038857) (s5 := 78393194496) (lo6 := 1604) (ub6 := 2941)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t3_2_2_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 23 ^ 3 = 20747929555353 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 2 * powSum 23 3 = 41548393082880 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 23 ^ 4 = 477202379773119 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 2 * powSum 23 4 = 955616307289344 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 252440058899979951 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 23 ^ 6 = 252440058899979951 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5806121354699538873 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 2 * 23 ^ 7 = 5806121354699538873 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 23 ^ 1 = 745199738283 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 3 * powSum 23 1 = 1489676451840 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2061 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 745199738283 - 1489676451840)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1489676451840 < 2 * 745199738283) hdef7)
        have hval : 1489676451840 / (2 * 745199738283 - 1489676451840) + 1 = 2061 := by norm_num
        omega
      have h7 : 2061 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2063 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2065 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 745199738283 * 2061 * 2063 * 2065 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 745199738283 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 23 ^ 3 = 394210661551707 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 3 * powSum 23 3 = 789528519475200 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 23 ^ 4 = 9066845215689261 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 3 * powSum 23 4 = 18159218017781760 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4796361119099619069 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 23 ^ 6 = 4796361119099619069 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 110316305739291238587 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 3 * 23 ^ 7 = 110316305739291238587 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 23 ^ 1 = 14158795027377 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 4 * powSum 23 1 = 28304058341376 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2092 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 14158795027377 - 28304058341376)
          (deficient_lower_p hp7.pos he7 (by norm_num : 28304058341376 < 2 * 14158795027377) hdef7)
        have hval : 28304058341376 / (2 * 14158795027377 - 28304058341376) + 1 = 2092 := by norm_num
        omega
      have h7 : 2092 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2094 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2096 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 14158795027377 * 2092 * 2094 * 2096 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14158795027377 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 23 ^ 3 = 7490002569482433 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 4 * powSum 23 3 = 15001150920929280 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 172270059098095959 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 23 ^ 4 = 172270059098095959 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 91130861262892762311 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 23 ^ 6 = 91130861262892762311 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2096009809046533533153 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 4 * 23 ^ 7 = 2096009809046533533153 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 23 ^ 1 = 5111325004883097 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 2 * powSum 19 6 * powSum 23 1 = 10217769176365056 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2094 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5111325004883097 - 10217769176365056)
          (deficient_lower_p hp7.pos he7 (by norm_num : 10217769176365056 < 2 * 5111325004883097) hdef7)
        have hval : 10217769176365056 / (2 * 5111325004883097 - 10217769176365056) + 1 = 2094 := by norm_num
        omega
      have h7 : 2094 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2096 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2098 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5111325004883097 * 2094 * 2096 * 2098 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5111325004883097 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2703890927583158313 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 23 ^ 3 = 2703890927583158313 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 62189491334412641199 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 23 ^ 4 = 62189491334412641199 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 32898240915904287194271 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 23 ^ 6 = 32898240915904287194271 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 756659541065798605468233 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 6 * 23 ^ 7 = 756659541065798605468233 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 97115175092778843 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 97115175092778843 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 97115175092778843 = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1845188326762798017 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1845188326762798017 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 1845188326762798017 = 3 * 7 * 11 ^ 3 * 13 ^ 2 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_4 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 3 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 * 23 ^ 1 = 348860819307 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 1 * powSum 23 1 = 695771504640 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 357 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 348860819307 - 695771504640)
          (deficient_lower_p hp7.pos he7 (by norm_num : 695771504640 < 2 * 348860819307) hdef7)
        have hval : 695771504640 / (2 * 348860819307 - 695771504640) + 1 = 357 := by norm_num
        omega
      have hub7 : p7 ≤ 1071 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 695771504640 < 2 * 348860819307) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 348860819307) (s5 := 695771504640) (lo6 := 357) (ub6 := 1071)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t3_4_1_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 * 23 ^ 3 = 184547373413403 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 1 * powSum 23 3 = 368758897459200 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1098 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 184547373413403 - 368758897459200)
          (deficient_lower_p hp7.pos he7 (by norm_num : 368758897459200 < 2 * 184547373413403) hdef7)
        have hval : 368758897459200 / (2 * 184547373413403 - 368758897459200) + 1 = 1098 := by norm_num
        omega
      have h7 : 1098 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1100 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1102 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 184547373413403 * 1098 * 1100 * 1102 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 184547373413403 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 * 23 ^ 4 = 4244589588508269 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 1 * powSum 23 4 = 8481483632040960 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1103 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 4244589588508269 - 8481483632040960)
          (deficient_lower_p hp7.pos he7 (by norm_num : 8481483632040960 < 2 * 4244589588508269) hdef7)
        have hval : 8481483632040960 / (2 * 4244589588508269 - 8481483632040960) + 1 = 1103 := by norm_num
        omega
      have h7 : 1103 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1105 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1107 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4244589588508269 * 1103 * 1105 * 1107 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4244589588508269 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2245387892320874301 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 * 23 ^ 6 = 2245387892320874301 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 51643921523380108923 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 1 * 23 ^ 7 = 51643921523380108923 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 * 23 ^ 1 = 6628355566833 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 2 * powSum 23 1 = 13254447163392 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 5855 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 6628355566833 - 13254447163392)
          (deficient_lower_p hp7.pos he7 (by norm_num : 13254447163392 < 2 * 6628355566833) hdef7)
        have hval : 13254447163392 / (2 * 6628355566833 - 13254447163392) + 1 = 5855 := by norm_num
        omega
      have h7 : 5855 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 5857 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 5859 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6628355566833 * 5855 * 5857 * 5859 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6628355566833 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 * 23 ^ 3 = 3506400094854657 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 2 * powSum 23 3 = 7024856996597760 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 80647202181657111 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 * 23 ^ 4 = 80647202181657111 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 42662369954096611719 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 * 23 ^ 6 = 42662369954096611719 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 981234508944222069537 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 2 * 23 ^ 7 = 981234508944222069537 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 * 23 ^ 1 = 125938755769827 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 3 * powSum 23 1 = 251869284679680 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 30616 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 125938755769827 - 251869284679680)
          (deficient_lower_p hp7.pos he7 (by norm_num : 251869284679680 < 2 * 125938755769827) hdef7)
        have hval : 251869284679680 / (2 * 125938755769827 - 251869284679680) + 1 = 30616 := by norm_num
        omega
      have h7 : 30616 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 30618 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 30620 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 125938755769827 * 30616 * 30618 * 30620 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 125938755769827 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 66621601802238483 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 * 23 ^ 3 = 66621601802238483 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1532296841451485109 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 * 23 ^ 4 = 1532296841451485109 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 810585029127835622661 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 * 23 ^ 6 = 810585029127835622661 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 18643455669940219321203 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 3 * 23 ^ 7 = 18643455669940219321203 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 * 23 ^ 1 = 2392836359626713 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 4 * powSum 19 4 * powSum 23 1 = 4785551197489152 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 39381 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2392836359626713 - 4785551197489152)
          (deficient_lower_p hp7.pos he7 (by norm_num : 4785551197489152 < 2 * 2392836359626713) hdef7)
        have hval : 4785551197489152 / (2 * 2392836359626713 - 4785551197489152) + 1 = 39381 := by norm_num
        omega
      have h7 : 39381 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 39383 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 39385 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2392836359626713 * 39381 * 39383 * 39385 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2392836359626713 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1265810434242531177 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 * 23 ^ 3 = 1265810434242531177 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 29113639987578217071 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 * 23 ^ 4 = 29113639987578217071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 15401115553428876830559 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 * 23 ^ 6 = 15401115553428876830559 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 354225657728864167102857 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 4 * 23 ^ 7 = 354225657728864167102857 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 863813925825243393 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 863813925825243393 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 863813925825243393 = 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 16412464590679624467 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 16412464590679624467 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 16412464590679624467 = 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 311836827222912864873 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 311836827222912864873 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 311836827222912864873 = 3 * 7 * 11 ^ 3 * 13 ^ 4 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_6 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 3 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 * 23 ^ 1 = 58957478462883 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 6 * powSum 19 1 * powSum 23 1 = 117585699102720 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 358 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 58957478462883 - 117585699102720)
          (deficient_lower_p hp7.pos he7 (by norm_num : 117585699102720 < 2 * 58957478462883) hdef7)
        have hval : 117585699102720 / (2 * 58957478462883 - 117585699102720) + 1 = 358 := by norm_num
        omega
      have h7 : 358 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 360 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 362 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 58957478462883 * 358 * 360 * 362 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 58957478462883 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 * 23 ^ 3 = 31188506106865107 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 6 * powSum 19 1 * powSum 23 3 = 62320420524441600 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1102 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 31188506106865107 - 62320420524441600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 62320420524441600 < 2 * 31188506106865107) hdef7)
        have hval : 62320420524441600 / (2 * 31188506106865107 - 62320420524441600) + 1 = 1102 := by norm_num
        omega
      have h7 : 1102 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1104 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1106 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 31188506106865107 * 1102 * 1104 * 1106 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 31188506106865107 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 717335640457897461 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 * 23 ^ 4 = 717335640457897461 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 379470553802227756869 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 * 23 ^ 6 = 379470553802227756869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8727822737451238407987 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 1 * 23 ^ 7 = 8727822737451238407987 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 * 23 ^ 1 = 1120192090794777 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 6 * powSum 19 2 * powSum 23 1 = 2240007567906816 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 5948 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1120192090794777 - 2240007567906816)
          (deficient_lower_p hp7.pos he7 (by norm_num : 2240007567906816 < 2 * 1120192090794777) hdef7)
        have hval : 2240007567906816 / (2 * 1120192090794777 - 2240007567906816) + 1 = 5948 := by norm_num
        omega
      have h7 : 5948 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 5950 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 5952 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1120192090794777 * 5948 * 5950 * 5952 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1120192090794777 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 592581616030437033 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 * 23 ^ 3 = 592581616030437033 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 13629377168700051759 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 * 23 ^ 4 = 13629377168700051759 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 7209940522242327380511 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 * 23 ^ 6 = 7209940522242327380511 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 165828632011573529751753 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 2 * 23 ^ 7 = 165828632011573529751753 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 * 23 ^ 1 = 21283649725100763 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 6 * powSum 19 3 * powSum 23 1 = 42566023075184640 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 33350 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 21283649725100763 - 42566023075184640)
          (deficient_lower_p hp7.pos he7 (by norm_num : 42566023075184640 < 2 * 21283649725100763) hdef7)
        have hval : 42566023075184640 / (2 * 21283649725100763 - 42566023075184640) + 1 = 33350 := by norm_num
        omega
      have h7 : 33350 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 33352 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33354 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 21283649725100763 * 33350 * 33352 * 33354 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 21283649725100763 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 11259050704578303627 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 * 23 ^ 3 = 11259050704578303627 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 258958166205300983421 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 * 23 ^ 4 = 258958166205300983421 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 136988869922604220229709 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 * 23 ^ 6 = 136988869922604220229709 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3150744008219897065283307 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 3 * 23 ^ 7 = 3150744008219897065283307 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 404389344776914497 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 404389344776914497 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 404389344776914497 = 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 145984553464466133417 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 145984553464466133417 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 145984553464466133417 = 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 2773706515824856534923 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 2773706515824856534923 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 2773706515824856534923 = 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 52700423800672274163537 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 52700423800672274163537 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 52700423800672274163537 = 3 * 7 * 11 ^ 3 * 13 ^ 6 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_3_8 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 3 * powSum 13 8 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 * 23 ^ 1 = 9963813860227227 := by norm_num
      have hs : 32 * powSum 11 3 * powSum 13 8 * powSum 19 1 * powSum 23 1 = 19871983463178240 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 358 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 9963813860227227 - 19871983463178240)
          (deficient_lower_p hp7.pos he7 (by norm_num : 19871983463178240 < 2 * 9963813860227227) hdef7)
        have hval : 19871983463178240 / (2 * 9963813860227227 - 19871983463178240) + 1 = 358 := by norm_num
        omega
      have h7 : 358 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 360 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 362 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 9963813860227227 * 358 * 360 * 362 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9963813860227227 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5270857532060203083 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 * 23 ^ 3 = 5270857532060203083 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 121229723237384670909 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 * 23 ^ 4 = 121229723237384670909 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 64130523592576490910861 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 * 23 ^ 6 = 64130523592576490910861 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1475002042629259290949803 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 1 * 23 ^ 7 = 1475002042629259290949803 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 189312463344317313 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 189312463344317313 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 2 * 23 ^ e6 := by
        rw [show 189312463344317313 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 2 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3596936803542028947 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 3596936803542028947 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 3 * 23 ^ e6 := by
        rw [show 3596936803542028947 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 3 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 68341799267298549993 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 68341799267298549993 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 68341799267298549993 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 24671389535494776547473 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 24671389535494776547473 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 24671389535494776547473 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 468756401174400754401987 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 468756401174400754401987 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 468756401174400754401987 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 8906371622313614333637753 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 8906371622313614333637753 ≤ 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 8906371622313614333637753 = 3 * 7 * 11 ^ 3 * 13 ^ 8 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_4_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 4 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 22706917233 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 45269222400 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 314 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 22706917233 - 45269222400)
          (deficient_lower_p hp7.pos he7 (by norm_num : 45269222400 < 2 * 22706917233) hdef7)
        have hval : 45269222400 / (2 * 22706917233 - 45269222400) + 1 = 314 := by norm_num
        omega
      have hub7 : p7 ≤ 940 := p6_ub_of_ab3 hp7 hp8 hp9 hp78 hp89 (by norm_num : 45269222400 < 2 * 22706917233) (by omega) (by norm_num) hab_raw
      exact get_checkW7_case (w5 := 22706917233) (s5 := 45269222400) (lo6 := 314) (ub6 := 940)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t4_2_1_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 12011959216257 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 1 * powSum 23 3 = 23992687872000 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 769 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12011959216257 - 23992687872000)
          (deficient_lower_p hp7.pos he7 (by norm_num : 23992687872000 < 2 * 12011959216257) hdef7)
        have hval : 23992687872000 / (2 * 12011959216257 - 23992687872000) + 1 = 769 := by norm_num
        omega
      have h7 : 769 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 771 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 773 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 12011959216257 * 769 * 771 * 773 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12011959216257 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 276275061973911 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 1 * powSum 23 4 = 551833707273600 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 771 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 276275061973911 - 551833707273600)
          (deficient_lower_p hp7.pos he7 (by norm_num : 551833707273600 < 2 * 276275061973911) hdef7)
        have hval : 551833707273600 / (2 * 276275061973911 - 551833707273600) + 1 = 771 := by norm_num
        omega
      have h7 : 771 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 773 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 775 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 276275061973911 * 771 * 773 * 775 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 276275061973911 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 146149507784198919 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 146149507784198919 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3361438679036575137 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 3361438679036575137 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1 = 431431427427 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 2 * powSum 23 1 = 862378686720 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1782 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 431431427427 - 862378686720)
          (deficient_lower_p hp7.pos he7 (by norm_num : 862378686720 < 2 * 431431427427) hdef7)
        have hval : 862378686720 / (2 * 431431427427 - 862378686720) + 1 = 1782 := by norm_num
        omega
      have h7 : 1782 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1784 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1786 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 431431427427 * 1782 * 1784 * 1786 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 431431427427 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 23 ^ 3 = 228227225108883 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 2 * powSum 23 3 = 457060703961600 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 23 ^ 4 = 5249226177504309 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 2 * powSum 23 4 = 10512432123562080 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2776840647899779461 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 23 ^ 6 = 2776840647899779461 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 63867334901694927603 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 2 * 23 ^ 7 = 63867334901694927603 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 23 ^ 1 = 8197197121113 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 3 * powSum 23 1 = 16387458508800 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2363 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 8197197121113 - 16387458508800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 16387458508800 < 2 * 8197197121113) hdef7)
        have hval : 16387458508800 / (2 * 8197197121113 - 16387458508800) + 1 = 2363 := by norm_num
        omega
      have h7 : 2363 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2365 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2367 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8197197121113 * 2363 * 2365 * 2367 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8197197121113 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 23 ^ 3 = 4336317277068777 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 3 * powSum 23 3 = 8685353009664000 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 99735297372581871 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 23 ^ 4 = 99735297372581871 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 52759972310095809759 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 23 ^ 6 = 52759972310095809759 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1213479363132203624457 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 3 * 23 ^ 7 = 1213479363132203624457 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 23 ^ 1 = 155746745301147 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 2 * powSum 19 4 * powSum 23 1 = 311363975128320 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2405 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 155746745301147 - 311363975128320)
          (deficient_lower_p hp7.pos he7 (by norm_num : 311363975128320 < 2 * 155746745301147) hdef7)
        have hval : 311363975128320 / (2 * 155746745301147 - 311363975128320) + 1 = 2405 := by norm_num
        omega
      have h7 : 2405 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2407 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2409 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 155746745301147 * 2405 * 2407 * 2409 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 155746745301147 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 82390028264306763 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 23 ^ 3 = 82390028264306763 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1894970650079055549 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 23 ^ 4 = 1894970650079055549 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1002439473891820385421 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 23 ^ 6 = 1002439473891820385421 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 23056107899511868864683 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 4 * 23 ^ 7 = 23056107899511868864683 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 56224575053714067 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 56224575053714067 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 56224575053714067 = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1068266926020567273 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1068266926020567273 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 1068266926020567273 = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 20297071594390778187 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 20297071594390778187 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 20297071594390778187 = 3 * 7 * 11 ^ 4 * 13 ^ 2 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_4_4 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 4 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 * 23 ^ 1 = 3837469012377 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 4 * powSum 19 1 * powSum 23 1 = 7653961804800 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 365 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3837469012377 - 7653961804800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 7653961804800 < 2 * 3837469012377) hdef7)
        have hval : 7653961804800 / (2 * 3837469012377 - 7653961804800) + 1 = 365 := by norm_num
        omega
      have hub7 : p7 ≤ 636 := by
        by_contra hgt
        have h7 : 637 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 639 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 641 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 3837469012377 * 637 * 639 * 641 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3837469012377 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 3837469012377) (s5 := 7653961804800) (lo6 := 365) (ub6 := 636)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t4_4_1_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 * 23 ^ 3 = 2030021107547433 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 4 * powSum 19 1 * powSum 23 3 = 4056599756544000 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1179 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2030021107547433 - 4056599756544000)
          (deficient_lower_p hp7.pos he7 (by norm_num : 4056599756544000 < 2 * 2030021107547433) hdef7)
        have hval : 4056599756544000 / (2 * 2030021107547433 - 4056599756544000) + 1 = 1179 := by norm_num
        omega
      have h7 : 1179 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1181 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1183 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2030021107547433 * 1179 * 1181 * 1183 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2030021107547433 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 46690485473590959 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 * 23 ^ 4 = 46690485473590959 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 24699266815529617311 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 * 23 ^ 6 = 24699266815529617311 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 568083136757181198153 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 1 * 23 ^ 7 = 568083136757181198153 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 1 = 72911911235163 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 4 * powSum 19 2 * powSum 23 1 = 145807972381440 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 9200 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 72911911235163 - 145807972381440)
          (deficient_lower_p hp7.pos he7 (by norm_num : 145807972381440 < 2 * 72911911235163) hdef7)
        have hval : 145807972381440 / (2 * 72911911235163 - 145807972381440) + 1 = 9200 := by norm_num
        omega
      have h7 : 9200 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 9202 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 9204 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 72911911235163 * 9200 * 9202 * 9204 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 72911911235163 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 38570401043401227 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 3 = 38570401043401227 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 887119223998228221 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 4 = 887119223998228221 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 469286069495062728909 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 6 = 469286069495062728909 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 10793579598386442764907 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 7 = 10793579598386442764907 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 * 23 ^ 1 = 1385326313468097 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 4 * powSum 19 3 * powSum 23 1 = 2770734173337600 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 732837619824623313 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 * 23 ^ 3 = 732837619824623313 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 16855265255966336199 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 * 23 ^ 4 = 16855265255966336199 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8916435320406191849271 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 * 23 ^ 6 = 8916435320406191849271 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 205078012369342412533233 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 3 * 23 ^ 7 = 205078012369342412533233 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 * 23 ^ 1 = 26321199955893843 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 4 * powSum 19 4 * powSum 23 1 = 52644331991504640 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 13923914776667842947 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 * 23 ^ 3 = 13923914776667842947 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 320250039863360387781 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 * 23 ^ 4 = 320250039863360387781 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 169412271087717645136149 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 * 23 ^ 6 = 169412271087717645136149 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3896482235017505838131427 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 4 * 23 ^ 7 = 3896482235017505838131427 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 9501953184077677323 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 9501953184077677323 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 9501953184077677323 = 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 180537110497475869137 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 180537110497475869137 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 180537110497475869137 = 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3430205099452041513603 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 3430205099452041513603 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 3430205099452041513603 = 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_4_6 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 4 * powSum 13 6 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 * 23 ^ 1 = 648532263091713 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 6 * powSum 19 1 * powSum 23 1 = 1293523008230400 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 366 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 648532263091713 - 1293523008230400)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1293523008230400 < 2 * 648532263091713) hdef7)
        have hval : 1293523008230400 / (2 * 648532263091713 - 1293523008230400) + 1 = 366 := by norm_num
        omega
      have h7 : 366 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 368 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 370 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 648532263091713 * 366 * 368 * 370 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 648532263091713 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 343073567175516177 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 * 23 ^ 3 = 343073567175516177 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 7890692045036872071 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 * 23 ^ 4 = 7890692045036872071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4174176091824505325559 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 * 23 ^ 6 = 4174176091824505325559 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 96006050111963622487857 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 1 * 23 ^ 7 = 96006050111963622487857 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 * 23 ^ 1 = 12322112998742547 := by norm_num
      have hs : 32 * powSum 11 4 * powSum 13 6 * powSum 19 2 * powSum 23 1 = 24641613306789120 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 9432 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 12322112998742547 - 24641613306789120)
          (deficient_lower_p hp7.pos he7 (by norm_num : 24641613306789120 < 2 * 12322112998742547) hdef7)
        have hval : 24641613306789120 / (2 * 12322112998742547 - 24641613306789120) + 1 = 9432 := by norm_num
        omega
      have h7 : 9432 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 9434 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 9436 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 12322112998742547 * 9432 * 9434 * 9436 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12322112998742547 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6518397776334807363 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 * 23 ^ 3 = 6518397776334807363 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 149923148855700569349 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 * 23 ^ 4 = 149923148855700569349 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 79309345744665601185621 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 * 23 ^ 6 = 79309345744665601185621 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1824114952127308827269283 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 2 * 23 ^ 7 = 1824114952127308827269283 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 234120146976108393 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 234120146976108393 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 3 * 23 ^ e6 := by
        rw [show 234120146976108393 = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 3 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 4448282792546059467 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 4448282792546059467 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 4448282792546059467 = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1605830088109127467587 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1605830088109127467587 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 1605830088109127467587 = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 30510771674073421884153 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 30510771674073421884153 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 30510771674073421884153 = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 579704661807395015798907 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 579704661807395015798907 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 579704661807395015798907 = 3 * 7 * 11 ^ 4 * 13 ^ 6 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_6_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 6 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 2747536985193 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 5477609640960 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 314 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 2747536985193 - 5477609640960)
          (deficient_lower_p hp7.pos he7 (by norm_num : 5477609640960 < 2 * 2747536985193) hdef7)
        have hval : 5477609640960 / (2 * 2747536985193 - 5477609640960) + 1 = 314 := by norm_num
        omega
      have hub7 : p7 ≤ 711 := by
        by_contra hgt
        have h7 : 712 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 714 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 716 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 2747536985193 * 712 * 714 * 716 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2747536985193 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 2747536985193) (s5 := 5477609640960) (lo6 := 314) (ub6 := 711)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t6_2_1_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 1453447065167097 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 1 * powSum 23 3 = 2903133109708800 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 772 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 1453447065167097 - 2903133109708800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 2903133109708800 < 2 * 1453447065167097) hdef7)
        have hval : 2903133109708800 / (2 * 1453447065167097 - 2903133109708800) + 1 = 772 := by norm_num
        omega
      have h7 : 772 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 774 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 776 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1453447065167097 * 772 * 774 * 776 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1453447065167097 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 33429282498843231 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 1 * powSum 23 4 = 66772289757037440 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 774 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 33429282498843231 - 66772289757037440)
          (deficient_lower_p hp7.pos he7 (by norm_num : 66772289757037440 < 2 * 33429282498843231) hdef7)
        have hval : 66772289757037440 / (2 * 33429282498843231 - 66772289757037440) + 1 = 774 := by norm_num
        omega
      have h7 : 774 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 776 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 778 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 33429282498843231 * 774 * 776 * 778 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 33429282498843231 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 17684090441888069199 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 17684090441888069199 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 406734080163425591577 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 406734080163425591577 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1 = 52203202718667 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 2 * powSum 23 1 = 104348463660288 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1801 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 52203202718667 - 104348463660288)
          (deficient_lower_p hp7.pos he7 (by norm_num : 104348463660288 < 2 * 52203202718667) hdef7)
        have hval : 104348463660288 / (2 * 52203202718667 - 104348463660288) + 1 = 1801 := by norm_num
        omega
      have h7 : 1801 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1803 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1805 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 52203202718667 * 1801 * 1803 * 1805 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52203202718667 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 23 ^ 3 = 27615494238174843 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 2 * powSum 23 3 = 55304685739952640 := by simp only [powSum]
      rw [hw, hs] at hdef6; omega
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 635156367478021389 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 23 ^ 4 = 635156367478021389 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 335997718395873314781 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 23 ^ 6 = 335997718395873314781 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 7727947523105086239963 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 2 * 23 ^ 7 = 7727947523105086239963 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 23 ^ 1 = 991860851654673 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 3 * powSum 23 1 = 1982894690027520 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2398 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 991860851654673 - 1982894690027520)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1982894690027520 < 2 * 991860851654673) hdef7)
        have hval : 1982894690027520 / (2 * 991860851654673 - 1982894690027520) + 1 = 2398 := by norm_num
        omega
      have h7 : 2398 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2400 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2402 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 991860851654673 * 2398 * 2400 * 2402 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 991860851654673 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 524694390525322017 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 23 ^ 3 = 524694390525322017 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 12067970982082406391 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 23 ^ 4 = 12067970982082406391 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6383956649521592980839 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 23 ^ 6 = 6383956649521592980839 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 146831002938996638559297 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 3 * 23 ^ 7 = 146831002938996638559297 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 23 ^ 1 = 18845356181438787 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 2 * powSum 19 4 * powSum 23 1 = 37675272991004928 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2441 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 18845356181438787 - 37675272991004928)
          (deficient_lower_p hp7.pos he7 (by norm_num : 37675272991004928 < 2 * 18845356181438787) hdef7)
        have hval : 37675272991004928 / (2 * 18845356181438787 - 37675272991004928) + 1 = 2441 := by norm_num
        omega
      have h7 : 2441 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2443 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2445 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 18845356181438787 * 2441 * 2443 * 2445 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18845356181438787 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 9969193419981118323 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 23 ^ 3 = 9969193419981118323 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 229291448659565721429 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 23 ^ 4 = 229291448659565721429 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 121295176340910266635941 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 23 ^ 6 = 121295176340910266635941 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2789789055840936132626643 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 4 * 23 ^ 7 = 2789789055840936132626643 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 6803173581499402107 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 6803173581499402107 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 6803173581499402107 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 129260298048488640033 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 129260298048488640033 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 129260298048488640033 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 2455945662921284160627 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 2455945662921284160627 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 2455945662921284160627 = 3 * 7 * 11 ^ 6 * 13 ^ 2 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_6_4 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 6 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 * 23 ^ 1 = 464333750497617 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 4 * powSum 19 1 * powSum 23 1 = 926135081425920 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 366 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 464333750497617 - 926135081425920)
          (deficient_lower_p hp7.pos he7 (by norm_num : 926135081425920 < 2 * 464333750497617) hdef7)
        have hval : 926135081425920 / (2 * 464333750497617 - 926135081425920) + 1 = 366 := by norm_num
        omega
      have h7 : 366 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 368 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 370 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 464333750497617 * 366 * 368 * 370 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 464333750497617 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 245632554013239393 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 * 23 ^ 3 = 245632554013239393 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5649548742304506039 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 * 23 ^ 4 = 5649548742304506039 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2988611284679083694631 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 * 23 ^ 6 = 2988611284679083694631 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 68738059547618924976513 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 1 * 23 ^ 7 = 68738059547618924976513 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 * 23 ^ 1 = 8822341259454723 := by norm_num
      have hs : 32 * powSum 11 6 * powSum 13 4 * powSum 19 2 * powSum 23 1 = 17642873301163776 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 9752 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 8822341259454723 - 17642873301163776)
          (deficient_lower_p hp7.pos he7 (by norm_num : 17642873301163776 < 2 * 8822341259454723) hdef7)
        have hval : 17642873301163776 / (2 * 8822341259454723 - 17642873301163776) + 1 = 9752 := by norm_num
        omega
      have h7 : 9752 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 9754 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 9756 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 8822341259454723 * 9752 * 9754 * 9756 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8822341259454723 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4667018526251548467 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 * 23 ^ 3 = 4667018526251548467 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 107341426103785614741 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 * 23 ^ 4 = 107341426103785614741 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 56783614408902590197989 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 * 23 ^ 6 = 56783614408902590197989 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1306023131404759574553747 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 2 * 23 ^ 7 = 1306023131404759574553747 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 167624483929639737 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 167624483929639737 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 3 * 23 ^ e6 := by
        rw [show 167624483929639737 = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 3 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3184865194663155003 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 3184865194663155003 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 3184865194663155003 = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1149736335273398956083 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1149736335273398956083 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 1149736335273398956083 = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 21844990370194580165577 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 21844990370194580165577 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 21844990370194580165577 = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 415054817033697023145963 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 415054817033697023145963 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 415054817033697023145963 = 3 * 7 * 11 ^ 6 * 13 ^ 4 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_7_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab_raw : 2 * (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 7 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 30222906837123 := by norm_num
      have hs : 32 * powSum 11 7 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 60253708861440 := by simp only [powSum]
      rw [hw, hs] at hdef7 hdef8 hab_raw ⊢
      rw [hs] at hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8; rw [hw] at hn_eq
      have hlo7 : 314 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 30222906837123 - 60253708861440)
          (deficient_lower_p hp7.pos he7 (by norm_num : 60253708861440 < 2 * 30222906837123) hdef7)
        have hval : 60253708861440 / (2 * 30222906837123 - 60253708861440) + 1 = 314 := by norm_num
        omega
      have hub7 : p7 ≤ 319 := by
        by_contra hgt
        have h7 : 320 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
        have h8 : 322 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
        have h9 : 324 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have hbig : 30222906837123 * 320 * 322 * 324 ≤ n := by
          rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 30222906837123 h7) h8) h9
        exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
      exact get_checkW7_case (w5 := 30222906837123) (s5 := 60253708861440) (lo6 := 314) (ub6 := 319)
        hp7 hp8 hp9 hlo7 hub7 hp78 hp89 he7 he8 he9 (by norm_num)
        hdef7 hdef8 (hn_eq ▸ hsize) hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
        (fun hlo hub => ok_t7_2_1_1_p6 hp7 hlo hub)
    · exfalso
      have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 15987917716838067 := by norm_num
      have hs : 32 * powSum 11 7 * powSum 13 2 * powSum 19 1 * powSum 23 3 = 31934465696563200 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 772 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 15987917716838067 - 31934465696563200)
          (deficient_lower_p hp7.pos he7 (by norm_num : 31934465696563200 < 2 * 15987917716838067) hdef7)
        have hval : 31934465696563200 / (2 * 15987917716838067 - 31934465696563200) + 1 = 772 := by norm_num
        omega
      have h7 : 772 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 774 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 776 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 15987917716838067 * 772 * 774 * 776 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15987917716838067 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 367722107487275541 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 367722107487275541 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 194524994860768761189 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 194524994860768761189 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 4474074881797681507347 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 4474074881797681507347 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1 = 574235229905337 := by norm_num
      have hs : 32 * powSum 11 7 * powSum 13 2 * powSum 19 2 * powSum 23 1 = 1147833153810432 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 1802 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 574235229905337 - 1147833153810432)
          (deficient_lower_p hp7.pos he7 (by norm_num : 1147833153810432 < 2 * 574235229905337) hdef7)
        have hval : 1147833153810432 / (2 * 574235229905337 - 1147833153810432) + 1 = 1802 := by norm_num
        omega
      have h7 : 1802 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 1804 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 1806 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 574235229905337 * 1802 * 1804 * 1806 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 574235229905337 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 303770436619923273 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 23 ^ 3 = 303770436619923273 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 6986720042258235279 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 23 ^ 4 = 6986720042258235279 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3695974902354606462591 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 23 ^ 6 = 3695974902354606462591 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 85007422754155948639593 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 2 * 23 ^ 7 = 85007422754155948639593 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 23 ^ 1 = 10910469368201403 := by norm_num
      have hs : 32 * powSum 11 7 * powSum 13 2 * powSum 19 3 * powSum 23 1 = 21811842607841280 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 2398 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 10910469368201403 - 21811842607841280)
          (deficient_lower_p hp7.pos he7 (by norm_num : 21811842607841280 < 2 * 10910469368201403) hdef7)
        have hval : 21811842607841280 / (2 * 10910469368201403 - 21811842607841280) + 1 = 2398 := by norm_num
        omega
      have h7 : 2398 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 2400 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 2402 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 10910469368201403 * 2398 * 2400 * 2402 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10910469368201403 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5771638295778542187 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 23 ^ 3 = 5771638295778542187 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 132747680802906470301 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 23 ^ 4 = 132747680802906470301 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 70223523144737522789229 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 23 ^ 6 = 70223523144737522789229 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1615141032328963024152267 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 3 * 23 ^ 7 = 1615141032328963024152267 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 207298917995826657 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 207298917995826657 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 207298917995826657 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 74834909396493423177 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 74834909396493423177 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 74834909396493423177 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1421863278533375040363 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1421863278533375040363 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 1421863278533375040363 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 27015402292134125766897 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 27015402292134125766897 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 27015402292134125766897 = 3 * 7 * 11 ^ 7 * 13 ^ 2 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_7_4 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 7 * powSum 13 4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 * 23 ^ 1 = 5107671255473787 := by norm_num
      have hs : 32 * powSum 11 7 * powSum 13 4 * powSum 19 1 * powSum 23 1 = 10187486370938880 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 366 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 5107671255473787 - 10187486370938880)
          (deficient_lower_p hp7.pos he7 (by norm_num : 10187486370938880 < 2 * 5107671255473787) hdef7)
        have hval : 10187486370938880 / (2 * 5107671255473787 - 10187486370938880) + 1 = 366 := by norm_num
        omega
      have h7 : 366 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 368 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 370 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 5107671255473787 * 366 * 368 * 370 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5107671255473787 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 2701958094145633323 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 * 23 ^ 3 = 2701958094145633323 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 62145036165349566429 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 * 23 ^ 4 = 62145036165349566429 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 32874724131469920640941 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 * 23 ^ 6 = 32874724131469920640941 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 756118655023808174741643 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 1 * 23 ^ 7 = 756118655023808174741643 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 97045753854001953 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 97045753854001953 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 2 * 23 ^ e6 := by
        rw [show 97045753854001953 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 2 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1843869323226037107 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1843869323226037107 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 3 * 23 ^ e6 := by
        rw [show 1843869323226037107 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 3 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 35033517141294705033 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 35033517141294705033 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 35033517141294705033 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 12647099688007388516913 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 12647099688007388516913 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 12647099688007388516913 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 240294894072140381821347 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 240294894072140381821347 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 240294894072140381821347 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 4565602987370667254605593 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 4565602987370667254605593 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 4565602987370667254605593 = 3 * 7 * 11 ^ 7 * 13 ^ 4 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_p_9_2 {n e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (_hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7)
    (hn_eq : n = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (_hdef6 : 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (_hdef8 : 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (_hab_raw : 2 * (3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (_hnot7_s8 : ¬ 7 ∣ 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot11_s8 : ¬ 11 ∣ 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot13_s8 : ¬ 13 ∣ 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot19_s8 : ¬ 19 ∣ 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (_hnot23_s8 : ¬ 23 ∣ 32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) :
    checkW7 p8 (3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
      (32 * powSum 11 9 * powSum 13 2 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) = true := by
  rcases he5_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he6_or with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hw : 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 1 * 23 ^ 1 = 3656971727291883 := by norm_num
      have hs : 32 * powSum 11 9 * powSum 13 2 * powSum 19 1 * powSum 23 1 = 7290698805964800 := by simp only [powSum]
      rw [hw, hs] at hdef7
      rw [hw] at hn_eq
      have hlo7 : 314 ≤ p7 := by
        have h := div_add_one_le_of_lt (by norm_num : 0 < 2 * 3656971727291883 - 7290698805964800)
          (deficient_lower_p hp7.pos he7 (by norm_num : 7290698805964800 < 2 * 3656971727291883) hdef7)
        have hval : 7290698805964800 / (2 * 3656971727291883 - 7290698805964800) + 1 = 314 := by norm_num
        omega
      have h7 : 314 ≤ p7 ^ e7 := le_trans hlo7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 316 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 318 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 3656971727291883 * 314 * 316 * 318 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3656971727291883 h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 1934538043737406107 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 1 * 23 ^ 3 = 1934538043737406107 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 44494375005960340461 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 1 * 23 ^ 4 = 44494375005960340461 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 23537524378153020103869 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 1 * 23 ^ 6 = 23537524378153020103869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 541363060697519462388987 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq, show 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 1 * 23 ^ 7 = 541363060697519462388987 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 69482462818545777 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 69482462818545777 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 2 * 23 ^ e6 := by
        rw [show 69482462818545777 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 2 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 1320166793552369763 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 1320166793552369763 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 3 * 23 ^ e6 := by
        rw [show 1320166793552369763 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 3 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 25083169077495025497 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 25083169077495025497 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 4 * 23 ^ e6 := by
        rw [show 25083169077495025497 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 4 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 9055024036975704204417 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 9055024036975704204417 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 6 * 23 ^ e6 := by
        rw [show 9055024036975704204417 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 6 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 172045456702538379883923 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 172045456702538379883923 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 7 * 23 ^ e6 := by
        rw [show 172045456702538379883923 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 7 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he6_ge : 1 ≤ e6 := by rcases he6_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6_ge) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3268863677348229217794537 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      have hm : 3268863677348229217794537 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 8 * 23 ^ e6 := by
        rw [show 3268863677348229217794537 = 3 * 7 * 11 ^ 9 * 13 ^ 2 * 19 ^ 8 * 23 by norm_num]
        exact Nat.mul_le_mul_left _ h6
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])


lemma check_all_tuples {n w8 s8 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he3 : 1 ≤ e3) (he4 : 2 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he3_big : ¬ 10 ≤ e3) (he4_big : ¬ 11 ≤ e4) (he5_big : ¬ 9 ≤ e5) (he6_big : ¬ 8 ≤ e6)
    (hp7_lo : 29 ≤ p7) (hnot_del : e3 = 1 → e4 = 2 → p7 ≤ 149)
    (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hw8_eq : w8 = 3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hs8_eq : s8 = 32 * powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8)
    (hn_eq : n = 3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hdef6 : 32 * powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 < 2 * (3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6))
    (hdef7 : 32 * powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 < 2 * (3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7))
    (hdef8 : s8 < 2 * w8)
    (hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hnot7_s8 : ¬ 7 ∣ s8) (hnot11_s8 : ¬ 11 ∣ s8) (hnot13_s8 : ¬ 13 ∣ s8)
    (hnot19_s8 : ¬ 19 ∣ s8) (hnot23_s8 : ¬ 23 ∣ s8) :
    checkW7 p8 w8 s8 = true := by
  subst hw8_eq hs8_eq
  have he3_ne2 : e3 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he3_ne5 : e3 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 11 5 := ⟨25308, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he3_ne8 : e3 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _) _)
  have he4_ne3 : e4 ≠ 3 := by
    rintro rfl; have hq : 7 ∣ powSum 13 3 := ⟨340, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne5 : e4 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 13 5 := ⟨57462, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne7 : e4 ≠ 7 := by
    rintro rfl; have hq : 7 ∣ powSum 13 7 := ⟨9711080, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne9 : e4 ≠ 9 := by
    rintro rfl; have hq : 7 ∣ powSum 13 9 := ⟨1641172522, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne10 : e4 ≠ 10 := by
    rintro rfl; have hq : 23 ∣ powSum 13 10 := ⟨6493334761, by simp only [powSum]⟩
    exact hnot23_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he5_ne5 : e5 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 19 5 := ⟨373380, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he6_ne2 : e6 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 23 2 := ⟨79, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he6_ne5 : e6 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 23 5 := ⟨961272, by simp only [powSum]⟩
    exact hnot7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he3_or : e3 = 1 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 9 := split_e3 he3 he3_big he3_ne2 he3_ne5 he3_ne8
  have he4_or : e4 = 2 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 8 := split_e4 he4 he4_big he4_ne3 he4_ne5 he4_ne7 he4_ne9 he4_ne10
  have he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8 := split_e5 he5 he5_big he5_ne5
  have he6_or : e6 = 1 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 6 ∨ e6 = 7 := split_e6 he6 he6_big he6_ne2 he6_ne5
  rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_1_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 (hnot_del rfl rfl) he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_1_4 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_1_6 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_1_8 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_3_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_3_4 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_3_6 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_3_8 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_4_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_4_4 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_4_6 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 109601952462499497 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 109601952462499497 ≤ 3 * 7 * 11 ^ 4 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 109601952462499497 = (3 * 7 * 11 ^ 4 * 13 ^ 8) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_6_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_6_4 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 78472403834097273 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 78472403834097273 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 78472403834097273 = (3 * 7 * 11 ^ 6 * 13 ^ 6) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 13261836247962439137 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 13261836247962439137 ≤ 3 * 7 * 11 ^ 6 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 13261836247962439137 = (3 * 7 * 11 ^ 6 * 13 ^ 8) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_7_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exact check_p_7_4 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 863196442175070003 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 863196442175070003 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 863196442175070003 = (3 * 7 * 11 ^ 7 * 13 ^ 6) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 145880198727586830507 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 145880198727586830507 ≤ 3 * 7 * 11 ^ 7 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 145880198727586830507 = (3 * 7 * 11 ^ 7 * 13 ^ 8) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he4_or with rfl | rfl | rfl | rfl
    · exact check_p_9_2 hsize hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 he5_or he6_or hn_eq hdef6 hdef7 hdef8 hab_raw hnot7_s8 hnot11_s8 hnot13_s8 hnot19_s8 hnot23_s8
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 618028221912328227 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 618028221912328227 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 4 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 618028221912328227 = (3 * 7 * 11 ^ 9 * 13 ^ 4) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 104446769503183470363 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 104446769503183470363 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 6 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 104446769503183470363 = (3 * 7 * 11 ^ 9 * 13 ^ 6) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
      have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
      have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have hbig : 17651504046038006491347 * 29 * 31 * 33 ≤ n := by
        rw [hn_eq]
        have hm : 17651504046038006491347 ≤ 3 * 7 * 11 ^ 9 * 13 ^ 8 * 19 ^ e5 * 23 ^ e6 := by
          rw [show 17651504046038006491347 = (3 * 7 * 11 ^ 9 * 13 ^ 8) * 19 * 23 by norm_num]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h6
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h7) h8) h9
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

/- ## Section 5: General `CovBad BAD39039` lifting from `3003`, abundance kill, and divisor-kill lemma -/

lemma powSum_ratio_mono {p k e : ℕ} (hle : k ≤ e) :
    powSum p k * p ^ e ≤ powSum p e * p ^ k := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [powSum, pow_succ]
    have h1 : powSum p k * (p ^ m * p) = (powSum p k * p ^ m) * p := by ring
    have h2 : (powSum p m * p + 1) * p ^ k = (powSum p m * p ^ k) * p + p ^ k := by ring
    have h3 : (powSum p k * p ^ m) * p ≤ (powSum p m * p ^ k) * p := Nat.mul_le_mul_right p ih
    omega

lemma coprime_3003e_gt13 {q : ℕ} (e2 e3 e4 : ℕ) (hq : q.Prime) (hq13 : 13 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq13)

lemma coprime_w6_gt23 {q : ℕ} (e2 e3 e4 e5 e6 : ℕ) (hq : q.Prime) (hq23 : 23 < q) :
    Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_3003e_gt13 e2 e3 e4 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq (by omega)))
    (coprime_pow_prime_of_lt (by norm_num) hq hq23)

lemma covBad_of_w8 {n e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (_hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :
    ∃ U8, CovBad BAD39039 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8) U8 ∧
      77 * (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8) ≤ 100 * U8 := by
  set w4 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4
  set U4 := 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 2342
  have hcov4 : CovBad BAD39039 w4 U4 := covBad_lift_3003 e2 e3 e4 he2 he3 he4
  have hw4_pos : 0 < w4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hU4_ge : 2342 ≤ U4 := Nat.le_mul_of_pos_left 2342
    (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
  have hrat4 : 77 * w4 ≤ 100 * U4 := by
    have hbase : 77 * 3003 ≤ 100 * 2342 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 3003 = w4 := by
      have h7 : 7 ^ (e2 - 1) * 7 ^ 1 = 7 ^ e2 := by rw [← pow_add, Nat.sub_add_cancel he2]
      have h11 : 11 ^ (e3 - 1) * 11 ^ 1 = 11 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      have h13 : 13 ^ (e4 - 1) * 13 ^ 1 = 13 ^ e4 := by rw [← pow_add, Nat.sub_add_cancel he4]
      calc 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * 3003
          = 3 * (7 ^ (e2 - 1) * 7 ^ 1) * (11 ^ (e3 - 1) * 11 ^ 1) * (13 ^ (e4 - 1) * 13 ^ 1) := by ring
        _ = w4 := by rw [h7, h11, h13]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * (77 * 3003) = 77 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) * (100 * 2342) = 100 * U4 by dsimp only [U4]; ring]
  have h19_pr : Nat.Prime 19 := by norm_num
  have h23_pr : Nat.Prime 23 := by norm_num
  have hcov5 := covBad_lift_new_prime_pow h19_pr hw4_pos
    (coprime_3003e_gt13 e2 e3 e4 h19_pr (by norm_num)) hcov4 bad_le_39039 bad_run_39039
    (by linarith only [hU4_ge] : (2 + 1) * 19 + 30 ≤ U4) e5
  set w5 := w4 * 19 ^ e5
  set U5 := 19 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have h5p : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
  have hU5_ge : 19 * 2342 ≤ U5 := Nat.mul_le_mul h5p hU4_ge
  have hrat5 : 77 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (19 ^ e5) hrat4
    linarith only [h1, show 19 ^ e5 * (77 * w4) = 77 * w5 by dsimp [w5]; ring,
      show 19 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hcop56 : Nat.Coprime w5 23 :=
    Nat.Coprime.mul_left (coprime_3003e_gt13 e2 e3 e4 h23_pr (by norm_num))
      (coprime_pow_prime_of_lt h19_pr h23_pr (by norm_num))
  have hcov6 := covBad_lift_new_prime_pow h23_pr hw5_pos hcop56 hcov5 bad_le_39039 bad_run_39039
    (by linarith only [hU5_ge] : (2 + 1) * 23 + 30 ≤ U5) e6
  set w6 := w5 * 23 ^ e6
  set U6 := 23 ^ e6 * U5
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos (by decide) e6)
  have h6p : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
  have hrat6 : 77 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (23 ^ e6) hrat5
    linarith only [h1, show 23 ^ e6 * (77 * w5) = 77 * w6 by dsimp [w6]; ring,
      show 23 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 1312311 ≤ w6 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ≤ 13 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 13
    have h1 : 3 * 7 * 11 * 13 * 19 * 23 ≤ w6 := by
      dsimp only [w6, w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 3 h2p) h3p) h4p) h5p) h6p
    have h2 : 1312311 = 3 * 7 * 11 * 13 * 19 * 23 := by norm_num
    rw [h2]; exact h1
  have hU6_ge : 1023454 ≤ U6 := by
    have h1 : 23 * (19 * 2342) ≤ U6 := Nat.mul_le_mul h6p hU5_ge
    have h2 : 1023454 = 23 * (19 * 2342) := by norm_num
    rw [h2]; exact h1
  set w7 := w6 * p7 ^ e7
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop67p : Nat.Coprime w6 p7 := coprime_w6_gt23 e2 e3 e4 e5 e6 hp7 (by linarith only [hp7_lo])
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (coprime_w6_gt23 e2 e3 e4 e5 e6 hp8 (by linarith only [hp7_lo, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hp7_lt : p7 < 92000 := by
    by_contra hge
    have hge' : 92000 ≤ p7 := not_lt.mp hge
    have h1 : 92000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 92000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 92000 ≤ p9 ^ e9 := le_trans (by linarith only [hge', hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have h4 : 1312311 * 92000 * 92000 * 92000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 30 ≤ U6 := by linarith only [hp7_lt, hU6_ge]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_39039 bad_run_39039 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 77 * w7 ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (77 * w6) = 77 * w7 by dsimp [w7]; ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  have hw7_ge : 38057019 ≤ w7 := by
    have h1 : 1312311 * 29 ≤ w7 :=
      Nat.mul_le_mul hw6_ge (le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7))
    have h2 : 38057019 = 1312311 * 29 := by norm_num
    rw [h2]; exact h1
  have hp8_lt : p8 < 5200000 := by
    by_contra hge
    have hge' : 5200000 ≤ p8 := not_lt.mp hge
    have h1 : 5200000 ≤ p8 ^ e8 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h2 : 5200000 ≤ p9 ^ e9 := le_trans (by linarith only [hge', hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have h3 : 38057019 * 5200000 * 5200000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw7_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep8 : (2 + 1) * p8 + 30 ≤ U7 := by linarith only [hw7_ge, hrat7, hp8_lt]
  have hcov8 := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_39039 bad_run_39039 hstep8 e8
  set U8 := p8 ^ e8 * U7
  have hrat8 : 77 * (w7 * p8 ^ e8) ≤ 100 * U8 := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7
    linarith only [h1, show p8 ^ e8 * (77 * w7) = 77 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * U8 by dsimp [U8]; ring]
  exact ⟨U8, hcov8, hrat8⟩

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

lemma kill_of_dvd_s8 {n e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 q : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hq_ge : 7 ≤ q) (hq_odd : Odd q)
    (hq_w8 : q ∣ 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hq_s8 : q ∣ sigma 1 (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hq_bad : ∀ b ∈ BAD39039, ¬ q ∣ b) :
    n.Pseudoperfect := by
  set w8 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8
  set s8 := sigma 1 w8
  have hw8_pos : 0 < w8 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4))
      (pow_pos (by decide) e5)) (pow_pos (by decide) e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
  have hcop89p : Nat.Coprime w8 p9 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w6_gt23 e2 e3 e4 e5 e6 hp9 (by linarith only [hp7_lo, hp78, hp89]))
      (coprime_pow_prime_of_lt hp7 hp9 (by linarith only [hp78, hp89])))
      (coprime_pow_prime_of_lt hp8 hp9 (by linarith only [hp89]))
  have hcop89 : Nat.Coprime w8 (p9 ^ e9) := hcop89p.pow_right e9
  have hsig_n : sigma 1 n = s8 * powSum p9 e9 := by
    rw [hn_eq, sigma_mul_coprime hcop89, powSum_eq_sigma hp9]
  have hdef8 : s8 < 2 * w8 := by
    apply deficient_sigma_lt (hprim w8 (Nat.mem_properDivisors.mpr ⟨⟨p9 ^ e9, hn_eq⟩, ?_⟩))
    have hb : 1 < p9 ^ e9 := lt_of_lt_of_le hp9.one_lt (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    rw [hn_eq]; exact lt_mul_of_one_lt_right hw8_pos hb
  have hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    rwa [hsig_n, hn_eq] at h2n
  have h2_s8 : 2 ∣ s8 := by
    have hcop3 : Nat.Coprime 3 (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · exact ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e2
      · exact ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e3
      · exact ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e4
      · exact ((Nat.coprime_primes Nat.prime_three (by norm_num)).mpr (by decide)).pow_right e5
      · exact ((Nat.coprime_primes Nat.prime_three (by norm_num)).mpr (by decide)).pow_right e6
      · exact ((Nat.coprime_primes Nat.prime_three hp7).mpr (by omega)).pow_right e7
      · exact ((Nat.coprime_primes Nat.prime_three hp8).mpr (by omega)).pow_right e8
    have hfac : w8 = 3 * (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
      dsimp only [w8]; ring
    have hs : s8 = sigma 1 3 * sigma 1 (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
      dsimp only [s8]; rw [hfac, sigma_mul_coprime hcop3]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    rw [hs, h3]; exact dvd_mul_of_dvd_left ⟨2, by norm_num⟩ _
  have hd8_ge8 : 8 ≤ 2 * w8 - s8 := by
    have hq_d : q ∣ 2 * w8 - s8 := Nat.dvd_sub (dvd_mul_of_dvd_right hq_w8 2) hq_s8
    have h2_d : 2 ∣ 2 * w8 - s8 := Nat.dvd_sub (dvd_mul_right 2 w8) h2_s8
    rcases hq_d with ⟨t, ht⟩
    rcases hq_odd with ⟨kq, rfl⟩
    rcases h2_d with ⟨m, hm⟩
    have ht_ge : 2 ≤ t := by
      have ht_pos : 0 < t := by
        by_contra h0; have : t = 0 := by omega
        rw [this, mul_zero] at ht; omega
      by_contra h1
      have : t = 1 := by omega
      rw [this, mul_one] at ht; omega
    have : (2 * kq + 1) * 2 ≤ (2 * kq + 1) * t := Nat.mul_le_mul_left _ ht_ge
    omega
  obtain ⟨U8, hcov8, hrat8⟩ := covBad_of_w8 hsize he2 he3 he4 he5 he6 hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 hn_eq
  have hrat8' : 77 * w8 ≤ 100 * U8 := hrat8
  have hp9_mul : 4 * p9 < w8 := lt_div4_of_mul8 hd8_ge8 (d7_mul_p8_lt hp9.one_lt hdef8 hab_raw)
  have hw8_ge : 1179767589 ≤ w8 := by
    have h2p : 7 ≤ 7 ^ e2 := Nat.le_self_pow (Nat.ne_of_gt he2) 7
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ≤ 13 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 13
    have h5p : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6p : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
    have h7p : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8p : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h1 : 3 * 7 * 11 * 13 * 19 * 23 * 29 * 31 ≤ w8 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2p) h3p) h4p) h5p) h6p) h7p) h8p
    have h2 : 1179767589 = 3 * 7 * 11 * 13 * 19 * 23 * 29 * 31 := by norm_num
    rw [h2]; exact h1
  have hstep9 : (2 + 1) * p9 + 30 ≤ U8 := by linarith only [hp9_mul, hw8_ge, hrat8']
  have hcov_n := covBad_lift_new_prime_pow hp9 hw8_pos hcop89p hcov8 bad_le_39039 bad_run_39039 hstep9 e9
  rw [← hn_eq] at hcov_n
  set Un := p9 ^ e9 * U8
  have hrat_n : 77 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p9 ^ e9) hrat8'
    rw [hn_eq]
    linarith only [h1, show p9 ^ e9 * (77 * w8) = 77 * (w8 * p9 ^ e9) by ring,
      show p9 ^ e9 * (100 * U8) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp9 (by linarith only [hp7_lo, hp78, hp89]) he9 hdef8 hcop89
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD39039 := by
    intro hmem
    have hq_sn : q ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left hq_s8 _
    have hq_n : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hq_w8 _
    have hq_E : q ∣ E := Nat.dvd_sub hq_sn (dvd_mul_of_dvd_right hq_n 2)
    exact hq_bad E hmem hq_E
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

lemma kill_e2_ge3 {n e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 3 ≤ e2) (he3 : 1 ≤ e3) (he4 : 2 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) : False := by
  set w6 := 3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6
  have hw6_pos : 0 < w6 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4))
      (pow_pos (by decide) e5)) (pow_pos (by decide) e6)
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef6 : sigma 1 w6 < 2 * w6 := by
    apply deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨⟨p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hn_eq]; ring⟩, ?_⟩))
    have hb : 1 < p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
      hgt1_mul (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (hgt1_pow hp9.one_lt he9)
    have hmul : n = w6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by rw [hn_eq]; ring
    rw [hmul]; exact lt_mul_of_one_lt_right hw6_pos hb
  have h19_pr : Nat.Prime 19 := by norm_num
  have h23_pr : Nat.Prime 23 := by norm_num
  have hsig6 : sigma 1 w6 = 4 * powSum 7 e2 * powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 := by
    have hc1 : Nat.Coprime 3 (7 ^ e2) := ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 * 7 ^ e2) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3) (13 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    have hc4 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4) (19 ^ e5) :=
      (coprime_3003e_gt13 e2 e3 e4 h19_pr (by norm_num)).pow_right e5
    have hc5 : Nat.Coprime (3 * 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5) (23 ^ e6) :=
      (Nat.Coprime.mul_left (coprime_3003e_gt13 e2 e3 e4 h23_pr (by norm_num))
        (coprime_pow_prime_of_lt h19_pr h23_pr (by norm_num))).pow_right e6
    dsimp only [w6]
    rw [sigma_mul_coprime hc5, sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    rw [h3, ← powSum_eq_sigma (by decide : Nat.Prime 7), ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma (by decide : Nat.Prime 13), ← powSum_eq_sigma h19_pr, ← powSum_eq_sigma h23_pr]
  have hm2 : 400 * 7 ^ e2 ≤ powSum 7 e2 * 343 := by
    have h := powSum_ratio_mono (p := 7) he2
    have hps : powSum 7 3 = 400 := by simp [powSum]
    have hpw : 7 ^ 3 = 343 := by norm_num
    rwa [hps, hpw] at h
  have hm3 : 12 * 11 ^ e3 ≤ powSum 11 e3 * 11 := by
    have h := powSum_ratio_mono (p := 11) he3
    have hps : powSum 11 1 = 12 := by simp [powSum]
    rwa [hps, pow_one] at h
  have hm4 : 183 * 13 ^ e4 ≤ powSum 13 e4 * 169 := by
    have h := powSum_ratio_mono (p := 13) he4
    have hps : powSum 13 2 = 183 := by simp [powSum]
    have hpw : 13 ^ 2 = 169 := by norm_num
    rwa [hps, hpw] at h
  have hm5 : 20 * 19 ^ e5 ≤ powSum 19 e5 * 19 := by
    have h := powSum_ratio_mono (p := 19) he5
    have hps : powSum 19 1 = 20 := by simp [powSum]
    rwa [hps, pow_one] at h
  have hm6 : 24 * 23 ^ e6 ≤ powSum 23 e6 * 23 := by
    have h := powSum_ratio_mono (p := 23) he6
    have hps : powSum 23 1 = 24 := by simp [powSum]
    rwa [hps, pow_one] at h
  have hprod : 4 * (400 * 7 ^ e2) * (12 * 11 ^ e3) * (183 * 13 ^ e4) * (20 * 19 ^ e5) * (24 * 23 ^ e6) ≤
      4 * (powSum 7 e2 * 343) * (powSum 11 e3 * 11) * (powSum 13 e4 * 169) * (powSum 19 e5 * 19) * (powSum 23 e6 * 23) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm2) hm3) hm4) hm5) hm6
  have hpos_p : 0 < 7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e2) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)) (pow_pos (by decide) e6)
  have hlt_c : 1671884214 * (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6) <
      1686528000 * (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) hpos_p
  have hlhs : 2 * w6 * (343 * 11 * 169 * 19 * 23) = 1671884214 * (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6) := by
    dsimp only [w6]; ring
  have hrhs1 : 4 * (400 * 7 ^ e2) * (12 * 11 ^ e3) * (183 * 13 ^ e4) * (20 * 19 ^ e5) * (24 * 23 ^ e6) =
      1686528000 * (7 ^ e2 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6) := by ring
  have hrhs2 : 4 * (powSum 7 e2 * 343) * (powSum 11 e3 * 11) * (powSum 13 e4 * 169) * (powSum 19 e5 * 19) * (powSum 23 e6 * 23) =
      sigma 1 w6 * (343 * 11 * 169 * 19 * 23) := by rw [hsig6]; ring
  have hab6 : 2 * w6 * (343 * 11 * 169 * 19 * 23) < sigma 1 w6 * (343 * 11 * 169 * 19 * 23) := by omega
  have : 2 * w6 < sigma 1 w6 := lt_of_mul_lt_mul_right hab6 (Nat.zero_le _)
  omega

/- ## Section 6: Main assembly for `e2 = 1, e4 ≥ 2` and connective `main` -/

lemma main_e2_1_e4_ge2 {n e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 1 ≤ e3) (he4 : 2 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_lo : 29 ≤ p7) (hnot_del : e3 = 1 → e4 = 2 → p7 ≤ 149)
    (hp78 : p7 + 2 ≤ p8) (hp89 : p8 + 2 ≤ p9)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hn_eq : n = 3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :
    n.Pseudoperfect := by
  by_cases he3_big : 10 ≤ e3
  · exfalso
    have h3 : 11 ^ 10 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_big
    have h4 : 13 ^ 2 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3 * 7 * 11 ^ 10 * 13 ^ 2 * 19 * 23 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3) h4) h5) h6) h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he4_big : 11 ≤ e4
  · exfalso
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 11 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_big
    have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3 * 7 * 11 * 13 ^ 11 * 19 * 23 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3) h4) h5) h6) h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he5_big : 9 ≤ e5
  · exfalso
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 2 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have h5 : 19 ^ 9 ≤ 19 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 19) he5_big
    have h6 : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3 * 7 * 11 * 13 ^ 2 * 19 ^ 9 * 23 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3) h4) h5) h6) h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he6_big : 8 ≤ e6
  · exfalso
    have h3 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4 : 13 ^ 2 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4
    have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6 : 23 ^ 8 ≤ 23 ^ e6 := Nat.pow_le_pow_right (by decide : 0 < 23) he6_big
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3 * 7 * 11 * 13 ^ 2 * 19 * 23 ^ 8 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3) h4) h5) h6) h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w6 := 3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5 * 23 ^ e6
  set s6 := 32 * powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6
  set w7 := w6 * p7 ^ e7
  set w8 := w7 * p8 ^ e8
  set s7 := s6 * powSum p7 e7
  set s8 := s7 * powSum p8 e8
  have hw6_pos : 0 < w6 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5)) (pow_pos (by decide) e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hw8_pos : 0 < w8 := Nat.mul_pos hw7_pos (pow_pos hp8.pos e8)
  have h19_pr : Nat.Prime 19 := by norm_num
  have h23_pr : Nat.Prime 23 := by norm_num
  have hcop67p : Nat.Coprime w6 p7 := by
    simpa [w6] using coprime_w6_gt23 1 e3 e4 e5 e6 hp7 (by linarith only [hp7_lo])
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (by simpa [w6] using coprime_w6_gt23 1 e3 e4 e5 e6 hp8 (by linarith only [hp7_lo, hp78]))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hcop89p : Nat.Coprime w8 p9 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (by simpa [w6] using coprime_w6_gt23 1 e3 e4 e5 e6 hp9 (by linarith only [hp7_lo, hp78, hp89]))
      (coprime_pow_prime_of_lt hp7 hp9 (by linarith only [hp78, hp89])))
      (coprime_pow_prime_of_lt hp8 hp9 (by linarith only [hp89]))
  have hcop89 : Nat.Coprime w8 (p9 ^ e9) := hcop89p.pow_right e9
  have hsig6 : sigma 1 w6 = s6 := by
    have hc1 : Nat.Coprime 3 7 := (Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide)
    have hc2 : Nat.Coprime (3 * 7) (11 ^ e3) :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right e3
    have hc3 : Nat.Coprime (3 * 7 * 11 ^ e3) (13 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_three (by decide)).mpr (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    have hc4 : Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ e4) (19 ^ e5) := by
      simpa using (coprime_3003e_gt13 1 e3 e4 h19_pr (by norm_num)).pow_right e5
    have hc5 : Nat.Coprime (3 * 7 * 11 ^ e3 * 13 ^ e4 * 19 ^ e5) (23 ^ e6) := by
      simpa using (Nat.Coprime.mul_left (coprime_3003e_gt13 1 e3 e4 h23_pr (by norm_num))
        (coprime_pow_prime_of_lt h19_pr h23_pr (by norm_num))).pow_right e6
    dsimp only [w6, s6]
    rw [sigma_mul_coprime hc5, sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 3 = 4 := by have := (powSum_eq_sigma Nat.prime_three 1).symm; simpa [powSum] using this
    have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
    rw [h3, h7, ← powSum_eq_sigma (by decide : Nat.Prime 11), ← powSum_eq_sigma (by decide : Nat.Prime 13),
      ← powSum_eq_sigma h19_pr, ← powSum_eq_sigma h23_pr]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hsig8 : sigma 1 w8 = s8 := by dsimp only [w8, s8]; rw [sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hsig_n : sigma 1 n = s8 * powSum p9 e9 := by rw [hn_eq, sigma_mul_coprime hcop89, hsig8, powSum_eq_sigma hp9]
  have h7_w8 : 7 ∣ w8 := by
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _) _) _
  by_cases h7_s8 : 7 ∣ s8
  · exact kill_of_dvd_s8 hsize hab_n hprim (by decide : 1 ≤ 1) he3 (by omega : 1 ≤ e4) he5 he6 hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9
      (by simpa [pow_one] using hn_eq) (by decide : 7 ≤ 7) (by decide)
      (by simpa [pow_one] using h7_w8) (by rw [pow_one]; change 7 ∣ sigma 1 w8; rwa [hsig8])
      (by intro b hb; simp only [BAD39039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h3_s8 : 3 ∣ s8 := by
    by_contra hnot3
    have he3_ge4 : 4 ≤ e3 := by
      by_contra hlt; have : e3 = 1 ∨ e3 = 2 ∨ e3 = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨4, by simp only [powSum]⟩ : 3 ∣ powSum 11 1) _) _) _) _) _) _)
      · exact h7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨19, by simp only [powSum]⟩ : 7 ∣ powSum 11 2) _) _) _) _) _) _)
      · exact hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (⟨488, by simp only [powSum]⟩ : 3 ∣ powSum 11 3) _) _) _) _) _) _)
    have he4_ge4 : 4 ≤ e4 := by
      by_contra hlt; have : e4 = 2 ∨ e4 = 3 := by omega
      rcases this with rfl | rfl
      · exact hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (⟨61, by simp only [powSum]⟩ : 3 ∣ powSum 13 2) _) _) _) _) _)
      · exact h7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (⟨340, by simp only [powSum]⟩ : 7 ∣ powSum 13 3) _) _) _) _) _)
    have he6_ge4 : 4 ≤ e6 := by
      by_contra hlt; have : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (⟨8, by simp only [powSum]⟩ : 3 ∣ powSum 23 1) _) _) _)
      · exact h7_s8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (⟨79, by simp only [powSum]⟩ : 7 ∣ powSum 23 2) _) _) _)
      · exact hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (⟨4240, by simp only [powSum]⟩ : 3 ∣ powSum 23 3) _) _) _)
    have h3 : 11 ^ 4 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 11) he3_ge4
    have h4 : 13 ^ 4 ≤ 13 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 13) he4_ge4
    have h5 : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6 : 23 ^ 4 ≤ 23 ^ e6 := Nat.pow_le_pow_right (by decide : 0 < 23) he6_ge4
    have h7 : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h9 : 33 ≤ p9 ^ e9 := le_trans (by linarith only [hp7_lo, hp78, hp89]) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have hbig : 3 * 7 * 11 ^ 4 * 13 ^ 4 * 19 * 23 ^ 4 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3) h4) h5) h6) h7) h8) h9
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have h4_s8 : 4 ∣ s8 := by
    dsimp only [s8, s7, s6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨8, by norm_num⟩ _) _) _) _) _) _
  have h12_s8 : 12 ∣ s8 := by
    have : Nat.Coprime 3 4 := by decide
    exact this.mul_dvd_of_dvd_of_dvd h3_s8 h4_s8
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
      (hgt1_mul (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (hgt1_pow hp9.one_lt he9))
      (by rw [hn_eq]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]; exact hdef_of_fac hw7_pos
      (hgt1_mul (hgt1_pow hp8.one_lt he8) (hgt1_pow hp9.one_lt he9)) (by rw [hn_eq]; ring)
  have hdef8 : s8 < 2 * w8 := by
    rw [← hsig8]; exact hdef_of_fac hw8_pos (hgt1_pow hp9.one_lt he9) hn_eq
  have hdef_prev9 : ∀ j, j < e9 → s8 * powSum p9 j < 2 * (w8 * p9 ^ j) := by
    intro j hj
    have hsigj : sigma 1 (w8 * p9 ^ j) = s8 * powSum p9 j := by
      rw [sigma_mul_coprime (hcop89p.pow_right j), hsig8, powSum_eq_sigma hp9]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w8 * p9 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w8 (Nat.pow_dvd_pow p9 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp9.one_lt hj) hw8_pos
  have hab_raw : 2 * (w8 * p9 ^ e9) < s8 * powSum p9 e9 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    rwa [hsig_n, hn_eq] at h2n
  have h3_w8 : 3 ∣ w8 := by
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _) _) _
  have h11_w8 : 11 ∣ w8 := by
    have hd : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (Nat.ne_of_gt he3)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h13_w8 : 13 ∣ w8 := by
    have hd : 13 ∣ 13 ^ e4 := dvd_pow_self 13 (by omega)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h19_w8 : 19 ∣ w8 := by
    have hd : 19 ∣ 19 ^ e5 := dvd_pow_self 19 (Nat.ne_of_gt he5)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h23_w8 : 23 ∣ w8 := by
    have hd : 23 ∣ 23 ^ e6 := dvd_pow_self 23 (Nat.ne_of_gt he6)
    dsimp only [w8, w7, w6]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w8 : Odd w8 := by
    have h3_odd : Odd 3 := ⟨1, by norm_num⟩
    have h7_odd : Odd 7 := ⟨3, by norm_num⟩
    have h11_odd : Odd 11 := ⟨5, by norm_num⟩
    have h13_odd : Odd 13 := ⟨6, by norm_num⟩
    have h19_odd : Odd 19 := ⟨9, by norm_num⟩
    have h23_odd : Odd 23 := ⟨11, by norm_num⟩
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp7_lo])
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp7_lo, hp78])
    dsimp only [w8, w7, w6]
    exact (((((((h3_odd.mul h7_odd).mul h11_odd.pow).mul h13_odd.pow).mul h19_odd.pow).mul h23_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow)
  have hodd_n : Odd n := by
    have hp9_odd : Odd p9 := hp9.odd_of_ne_two (by linarith only [hp7_lo, hp78, hp89])
    rw [hn_eq]; exact hodd_w8.mul hp9_odd.pow
  have hd8_ge8 : 8 ≤ 2 * w8 - s8 := by
    by_contra hlt
    have hd8_6 : 2 * w8 - s8 = 6 := d7_eq6_of_le7 hodd_w8 h3_w8 h12_s8 hdef8 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w8 → ¬ q ∣ 6 → ¬ q ∣ s8 := by
      intro q hqw hq6 hqs
      have hqd : q ∣ 2 * w8 - s8 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rw [hd8_6] at hqd; exact hq6 hqd
    have hchk := check_all_tuples hsize hp7 hp8 hp9 he3 he4 he5 he6 he3_big he4_big he5_big he6_big
      hp7_lo hnot_del hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw
      (hnot_dvd h7_w8 (by norm_num))
      (hnot_dvd h11_w8 (by norm_num))
      (hnot_dvd h13_w8 (by norm_num))
      (hnot_dvd h19_w8 (by norm_num))
      (hnot_dvd h23_w8 (by norm_num))
    exact hlt (checkW7_d7_ge8 hdef8 hchk)
  obtain ⟨U8, hcov8, hrat8⟩ := covBad_of_w8 hsize (by decide : 1 ≤ 1) he3 (by omega : 1 ≤ e4) he5 he6 hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9 (by simpa [pow_one] using hn_eq)
  have hcov8' : CovBad BAD39039 w8 U8 := by simpa [pow_one] using hcov8
  have hrat8' : 77 * w8 ≤ 100 * U8 := by simpa [pow_one] using hrat8
  have hp9_mul : 4 * p9 < w8 := lt_div4_of_mul8 hd8_ge8 (d7_mul_p8_lt hp9.one_lt hdef8 hab_raw)
  have hw8_ge : 1179767589 ≤ w8 := by
    have h3p : 11 ≤ 11 ^ e3 := Nat.le_self_pow (Nat.ne_of_gt he3) 11
    have h4p : 13 ≤ 13 ^ e4 := Nat.le_self_pow (by omega) 13
    have h5p : 19 ≤ 19 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 19
    have h6p : 23 ≤ 23 ^ e6 := Nat.le_self_pow (Nat.ne_of_gt he6) 23
    have h7p : 29 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8p : 31 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h1 : 3 * 7 * 11 * 13 * 19 * 23 * 29 * 31 ≤ w8 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 7) h3p) h4p) h5p) h6p) h7p) h8p
    have h2 : 1179767589 = 3 * 7 * 11 * 13 * 19 * 23 * 29 * 31 := by norm_num
    rw [h2]; exact h1
  have hstep9 : (2 + 1) * p9 + 30 ≤ U8 := by linarith only [hp9_mul, hw8_ge, hrat8']
  have hcov_n := covBad_lift_new_prime_pow hp9 hw8_pos hcop89p hcov8' bad_le_39039 bad_run_39039 hstep9 e9
  rw [← hn_eq] at hcov_n
  set Un := p9 ^ e9 * U8
  have hrat_n : 77 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p9 ^ e9) hrat8'
    rw [hn_eq]
    linarith only [h1, show p9 ^ e9 * (77 * w8) = 77 * (w8 * p9 ^ e9) by ring,
      show p9 ^ e9 * (100 * U8) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp9 (by linarith only [hp7_lo, hp78, hp89]) he9 (by rwa [hsig8]) hcop89
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD39039 := by
    intro hmem
    have hE_eq : E = s8 * powSum p9 e9 - 2 * (w8 * p9 ^ e9) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h3_n : 3 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h3_w8 _
    have h12_sn : 12 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h12_s8 _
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
    have hnot_sn : ∀ {q : ℕ}, q ∣ w8 → ¬ q ∣ 6 → ¬ q ∣ 30 → ¬ q ∣ s8 * powSum p9 e9 := by
      intro q hqw hq6 hq30 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h6 | h30
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h30] at hqE; exact hq30 hqE
    have hnot7_sn := hnot_sn h7_w8 (by norm_num) (by norm_num)
    have hnot11_sn := hnot_sn h11_w8 (by norm_num) (by norm_num)
    have hnot13_sn := hnot_sn h13_w8 (by norm_num) (by norm_num)
    have hnot19_sn := hnot_sn h19_w8 (by norm_num) (by norm_num)
    have hnot23_sn := hnot_sn h23_w8 (by norm_num) (by norm_num)
    have hchk := check_all_tuples hsize hp7 hp8 hp9 he3 he4 he5 he6 he3_big he4_big he5_big he6_big
      hp7_lo hnot_del hp78 hp89 he7 he8 he9 rfl rfl hn_eq hdef6 hdef7 hdef8 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot13_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot23_sn (dvd_mul_of_dvd_left h _))
    have hs8_30 : 30 < s8 := by
      have hpos : 1 ≤ powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e3) (powSum_pos 13 e4))
          (powSum_pos 19 e5)) (powSum_pos 23 e6)) (powSum_pos p7 e7)) (powSum_pos p8 e8)
      have hmul : s8 = 32 * (powSum 11 e3 * powSum 13 e4 * powSum 19 e5 * powSum 23 e6 * powSum p7 e7 * powSum p8 e8) := by
        dsimp only [s8, s7, s6]; ring
      linarith only [hpos, hmul]
    have hkill9 : hasKill39039 (powSum p9 e9) = false :=
      hasKill39039_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot11_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot13_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot19_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
        (fun h0 => hnot23_sn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp9 (by linarith only [hp89]) (by linarith only [hp7_lo, hp78, hp89]) he9 hs8_30 hdef8 (hn_eq ▸ hsize) hab_raw hdef_prev9
      hkill9 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro hcov xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨hx1_pr, hx1p, hx1_le, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨hx2_pr, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨hx3_pr, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨hx4_pr, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨hx5_pr, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨x6, xs6, ⟨hx6_pr, hx6p, hx6_le, _⟩, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  dsimp only at hx1_le hx2_le hx3_le hx4_le hx5_le hx6_le
  have he1 : x1.2 = 1 := (hx1e rfl).symm
  rcases ys with _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | ⟨⟨p9, e9⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp7_25, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, hp89, hp9_2, hp9, hp9_odd, he9, htr⟩
    have hp7_lo : 29 ≤ p7 := by
      by_contra hlt
      have hlt' : p7 < 29 := not_le.mp hlt
      interval_cases p7 <;> norm_num at hp7
    have hn_gen : n = 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, he1]
      ring
    by_cases he4_eq1 : x4.2 = 1
    · have h7_w8 : 7 ∣ 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 := by
        have hd : 7 ∣ 7 ^ x2.2 := dvd_pow_self 7 (Nat.ne_of_gt hx2_le)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _
      have h7_s8 : 7 ∣ sigma 1 (3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
        have hcop13 : Nat.Coprime 13 (3 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
          refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
          · exact (Nat.coprime_primes (by decide) Nat.prime_three).mpr (by decide)
          · exact ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right x2.2
          · exact ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right x3.2
          · exact ((Nat.coprime_primes (by decide) (by norm_num)).mpr (by decide)).pow_right x5.2
          · exact ((Nat.coprime_primes (by decide) (by norm_num)).mpr (by decide)).pow_right x6.2
          · exact ((Nat.coprime_primes (by decide) hp7).mpr (by omega)).pow_right e7
          · exact ((Nat.coprime_primes (by decide) hp8).mpr (by omega)).pow_right e8
        have hfac : 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 =
            13 * (3 * 7 ^ x2.2 * 11 ^ x3.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
          rw [he4_eq1]; ring
        rw [hfac, sigma_mul_coprime hcop13]
        have h13 : sigma 1 13 = 14 := by have := (powSum_eq_sigma (by decide : Nat.Prime 13) 1).symm; simpa [powSum] using this
        rw [h13]; exact dvd_mul_of_dvd_left ⟨2, by norm_num⟩ _
      exact hweird.2 (kill_of_dvd_s8 hsize hweird.1 hprim hx2_le hx3_le hx4_le hx5_le hx6_le hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9
        hn_gen le_rfl (by decide) h7_w8 h7_s8
        (by intro b hb; simp only [BAD39039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    · have he4_ge2 : 2 ≤ x4.2 := by omega
      by_cases he2_ge3 : 3 ≤ x2.2
      · exact kill_e2_ge3 hprim he2_ge3 hx3_le he4_ge2 hx5_le hx6_le hp7 hp8 hp9 he7 he8 he9 hn_gen
      · by_cases he2_eq2 : x2.2 = 2
        · have h19_w8 : 19 ∣ 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 := by
            have hd : 19 ∣ 19 ^ x5.2 := dvd_pow_self 19 (Nat.ne_of_gt hx5_le)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
          have h19_s8 : 19 ∣ sigma 1 (3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
            have hcop7 : Nat.Coprime (7 ^ 2) (3 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
              refine (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
                (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_).pow_left 2
              · exact (Nat.coprime_primes (by decide) Nat.prime_three).mpr (by decide)
              · exact ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right x3.2
              · exact ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right x4.2
              · exact ((Nat.coprime_primes (by decide) (by norm_num)).mpr (by decide)).pow_right x5.2
              · exact ((Nat.coprime_primes (by decide) (by norm_num)).mpr (by decide)).pow_right x6.2
              · exact ((Nat.coprime_primes (by decide) hp7).mpr (by omega)).pow_right e7
              · exact ((Nat.coprime_primes (by decide) hp8).mpr (by omega)).pow_right e8
            have hfac : 3 * 7 ^ x2.2 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 =
                7 ^ 2 * (3 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8) := by
              rw [he2_eq2]; ring
            rw [hfac, sigma_mul_coprime hcop7]
            have h7 : sigma 1 (7 ^ 2) = 57 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 2).symm; simpa [powSum] using this
            rw [h7]; exact dvd_mul_of_dvd_left ⟨3, by norm_num⟩ _
          exact hweird.2 (kill_of_dvd_s8 hsize hweird.1 hprim hx2_le hx3_le hx4_le hx5_le hx6_le hp7 hp8 hp9 hp7_lo hp78 hp89 he7 he8 he9
            hn_gen (by decide) (by decide) h19_w8 h19_s8
            (by intro b hb; simp only [BAD39039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
        · have he2_eq1 : x2.2 = 1 := by omega
          by_cases hdel : x3.2 = 1 ∧ x4.2 = 2 ∧ 151 ≤ p7
          · refine hcov [x1, x2, x3, x4, x5, x6] [(p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, hys_len⟩ hpc hsize hweird hprim
            · exact List.Forall₂.cons ⟨hx1_pr, hx1p, hx1_le, hx1e⟩
                (List.Forall₂.cons ⟨hx2_pr, hx2p, hx2_le, fun _ => he2_eq1.symm⟩
                  (List.Forall₂.cons ⟨hx3_pr, hx3p, hx3_le, fun _ => hdel.1.symm⟩
                    (List.Forall₂.cons ⟨hx4_pr, hx4p, hdel.2.1.symm.le, fun _ => hdel.2.1.symm⟩
                      (List.Forall₂.cons ⟨hx5_pr, hx5p, hx5_le, fun h => by cases h⟩
                        (List.Forall₂.cons ⟨hx6_pr, hx6p, hx6_le, fun h => by cases h⟩ List.Forall₂.nil)))))
            · exact ⟨hdel.2.2, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, hp89, hp9_2, hp9, hp9_odd, he9, htr⟩
          · have hnot_del : x3.2 = 1 → x4.2 = 2 → p7 ≤ 149 := by
              intro h3 h4
              have hlt : p7 < 151 := by by_contra hge; exact hdel ⟨h3, h4, not_lt.mp hge⟩
              rcases hp7_odd with ⟨k, hk⟩; omega
            have hn_eq : n = 3 * 7 * 11 ^ x3.2 * 13 ^ x4.2 * 19 ^ x5.2 * 23 ^ x6.2 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
              simpa [he2_eq1] using hn_gen
            exact hweird.2 (main_e2_1_e4_ge2 hsize hweird.1 hprim hx3_le he4_ge2 hx5_le hx6_le hp7 hp8 hp9 hp7_lo hnot_del hp78 hp89 he7 he8 he9 hn_eq)
  · simp at hys_len

end OMA.OddWeirdConn39039_19_23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.OddWeirdConn39039_19_23.main
