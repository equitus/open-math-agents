import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H4`

Proves that every odd primitive abundant number `n < 10^21` with exactly 6 distinct prime
factors `[3, 5, p, q, r, s]`, `7 ∤ n`, `3 ≤ v_3(n) ≤ 30`, `2 ≤ v_5(n) ≤ 20`, and `13 ≤ p ≤ 53`
satisfying the `H4` hypotheses is pseudoperfect.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `675 = 3^3 * 5^2`:** `BAD675 = [2, 7, 11, 22]` (`H = 22`, `step = 1`,
   `U = 542`, `80 * 675 ≤ 100 * 542`) with just two `checkModCover` certificates (`p = 3` and
   `p = 5`), lifted across `3^e3 * 5^e5` and then across `p^e3' * q^e4 * r^e5' * s^e6`.
2. **Deficiency bounds (`ok_w6h4_d3_d4` & `ok_w6h4_d5_small`):**
   - `ok_w6h4_d3_d4` proves `36 ≤ D3` and `12 ≤ D4`, guaranteeing `2 * q + 22 ≤ U3` and
     `2 * r + 22 ≤ U4`.
   - `ok_w6h4_d5_small` proves `6 ≤ D5` for all `w5 < 51,000,000,000`, guaranteeing
     `2 * s + 22 ≤ U5` (for `w5 ≥ 51,000,000,000`, `w5 * s < 10^21` directly gives `2 * s + 22 ≤ U5`).
3. **Hole elimination (`E ∉ [2, 7, 11, 22]`):**
   - `E ∈ {7, 11}` (odd excess ⇒ odd `sigma 1 n` ⇒ all 6 exponents even, `3 ∤ sigma 1 n ∧ 5 ∤ sigma 1 n`):
     eliminated by `ok_w6h4_sq` (974 odd-square `w5` leaves).
   - `E ∈ {2, 22}` (`3 ∤ sigma 1 n ∧ 5 ∤ sigma 1 n`): eliminated by 6 balanced `decide +kernel`
     certificates (`ok_w6h4_e22_*`) using `MOD210` residue filtering and quadratic pruning.
-/

namespace OMA.OddWeirdW7H3H3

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

def LIM6 : ℕ := 10 ^ 13

def BAD19 : List ℕ := [2, 5, 6, 7, 8, 16, 25, 35]
def BAD23 : List ℕ := [2, 5, 6, 7, 8, 16, 19, 22, 25]

lemma ok_props_bad19 : checkBadProps BAD19 35 4 = true := by decide
lemma bad_le_bad19 : ∀ b ∈ BAD19, b ≤ 35 := (checkBadProps_sound ok_props_bad19).1
lemma bad_run_bad19 : ∀ a, 4 ≤ a → ∃ d ≤ 4, (a - d) ∉ BAD19 := (checkBadProps_sound ok_props_bad19).2

lemma ok_props_bad23 : checkBadProps BAD23 25 4 = true := by decide
lemma bad_le_bad23 : ∀ b ∈ BAD23, b ≤ 25 := (checkBadProps_sound ok_props_bad23).1
lemma bad_run_bad23 : ∀ a, 4 ≤ a → ∃ d ≤ 4, (a - d) ∉ BAD23 := (checkBadProps_sound ok_props_bad23).2

def badOfP4 (p4 : ℕ) : List ℕ := if p4 = 19 then BAD19 else BAD23
def HOfP4 (p4 : ℕ) : ℕ := if p4 = 19 then 35 else 25

lemma bad_le_of_p4 (p4 : ℕ) : ∀ b ∈ badOfP4 p4, b ≤ HOfP4 p4 := by
  unfold badOfP4 HOfP4; split_ifs
  · exact bad_le_bad19
  · exact bad_le_bad23

lemma bad_run_of_p4 (p4 : ℕ) : ∀ a, 4 ≤ a → ∃ d ≤ 4, (a - d) ∉ badOfP4 p4 := by
  unfold badOfP4; split_ifs
  · exact bad_run_bad19
  · exact bad_run_bad23

lemma HOfP4_le35 (p4 : ℕ) : HOfP4 p4 ≤ 35 := by
  unfold HOfP4; split_ifs <;> omega

lemma ok_cov_95931 : checkCovBad BAD19 35 95931 135 [1, 3, 9, 11, 17, 19, 27, 33, 51] [57, 99, 153, 171, 187, 209, 297, 323, 459, 513, 561, 627, 969, 1683, 1881, 2907, 3553, 5049, 5643, 8721, 10659, 31977] = true := by decide +kernel
lemma ok_cov_116127 : checkCovBad BAD23 25 116127 65 [1, 3, 9, 11, 17, 23, 27] [33, 51, 69, 99, 153, 187, 207, 253, 297, 391, 459, 561, 621, 759, 1173, 1683, 2277, 3519, 4301, 5049, 6831, 10557, 12903, 38709] = true := by decide +kernel

lemma ok_mod_95931_3 : checkModCover 95931 3 12 [1, 11] = true := by decide +kernel
lemma ok_mod_95931_11 : checkModCover 95931 11 30 [1, 3, 9, 17] = true := by decide +kernel
lemma ok_mod_95931_17 : checkModCover 95931 17 43 [1, 3, 9, 11, 19] = true := by decide +kernel
lemma ok_mod_95931_19 : checkModCover 95931 19 68 [1, 3, 9, 11, 17, 27] = true := by decide +kernel

lemma ok_mod_116127_3 : checkModCover 116127 3 12 [1, 11] = true := by decide +kernel
lemma ok_mod_116127_11 : checkModCover 116127 11 30 [1, 3, 9, 17] = true := by decide +kernel
lemma ok_mod_116127_17 : checkModCover 116127 17 74 [1, 3, 9, 11, 23, 27] = true := by decide +kernel
lemma ok_mod_116127_23 : checkModCover 116127 23 68 [1, 3, 9, 11, 17, 27] = true := by decide +kernel

lemma covBad_base_w4_aux {bad : List ℕ} {p4 M U H MB3 MB11 MB17 MB4 : ℕ}
    {bf3 bf11 bf17 bf4 : List ℕ} {e3 e11 e17 e4 : ℕ}
    (hp4 : p4.Prime) (hM : M = 3 ^ 3 * 11 * 17 * p4) (hM_pos : 0 < M)
    (hcov : CovBad bad M U) (hbad_le : ∀ b ∈ bad, b ≤ H)
    (hmod3 : checkModCover M 3 MB3 bf3 = true)
    (hmod11 : checkModCover M 11 MB11 bf11 = true)
    (hmod17 : checkModCover M 17 MB17 bf17 = true)
    (hmod4 : checkModCover M p4 MB4 bf4 = true)
    (hs3 : 3 * (H + 1) + MB3 ≤ U + 1)
    (hs11 : 11 * (H + 1) + MB11 ≤ U + 1)
    (hs17 : 17 * (H + 1) + MB17 ≤ U + 1)
    (hs4 : p4 * (H + 1) + MB4 ≤ U + 1)
    (hrat : 78 * M ≤ 100 * U)
    (hU_lo : 70000 ≤ U)
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he4 : 1 ≤ e4) :
    ∃ U4, CovBad bad (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4) U4 ∧
      78 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4) ≤ 100 * U4 ∧ 70000 ≤ U4 := by
  set a3 := 3 ^ (e3 - 3)
  set a11 := 11 ^ (e11 - 1)
  set a17 := 17 ^ (e17 - 1)
  set a4 := p4 ^ (e4 - 1)
  have ha3 : 0 < a3 := pow_pos (by decide) _
  have ha11 : 0 < a11 := pow_pos (by decide) _
  have ha17 : 0 < a17 := pow_pos (by decide) _
  have ha4 : 0 < a4 := pow_pos hp4.pos _
  have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_three hM_pos hcov
    hbad_le (checkModCover_sound hmod3) hs3 (e3 - 3)
  have hU1 : U ≤ a3 * U := Nat.le_mul_of_pos_left U ha3
  have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11) (Nat.mul_pos hM_pos ha3) h1
    hbad_le (modCover_mul_right (checkModCover_sound hmod11) a3) (by dsimp only [a3] at hU1; omega) (e11 - 1)
  have hU2 : U ≤ a11 * (a3 * U) := le_trans hU1 (Nat.le_mul_of_pos_left _ ha11)
  have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
    (Nat.mul_pos (Nat.mul_pos hM_pos ha3) ha11) h2
    hbad_le (modCover_mul_right (modCover_mul_right (checkModCover_sound hmod17) a3) a11) (by dsimp only [a11, a3] at hU2; omega) (e17 - 1)
  have hU3 : U ≤ a17 * (a11 * (a3 * U)) := le_trans hU2 (Nat.le_mul_of_pos_left _ ha17)
  have h4 := covBad_lift_same_prime_pow_of_check hp4
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos ha3) ha11) ha17) h3
    hbad_le (modCover_mul_right (modCover_mul_right (modCover_mul_right (checkModCover_sound hmod4) a3) a11) a17)
    (by dsimp only [a17, a11, a3] at hU3; omega) (e4 - 1)
  have hU4 : U ≤ a4 * (a17 * (a11 * (a3 * U))) := le_trans hU3 (Nat.le_mul_of_pos_left _ ha4)
  have hm_eq : M * a3 * a11 * a17 * a4 = 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 := by
    have hp3 : 3 ^ 3 * a3 = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_of_le he3]
    have hp11 : 11 * a11 = 11 ^ e11 := by rw [← pow_succ', Nat.sub_add_cancel he11]
    have hp17 : 17 * a17 = 17 ^ e17 := by rw [← pow_succ', Nat.sub_add_cancel he17]
    have hpp4 : p4 * a4 = p4 ^ e4 := by rw [← pow_succ', Nat.sub_add_cancel he4]
    rw [hM]
    calc 3 ^ 3 * 11 * 17 * p4 * a3 * a11 * a17 * a4
        = (3 ^ 3 * a3) * (11 * a11) * (17 * a17) * (p4 * a4) := by ring
      _ = 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 := by rw [hp3, hp11, hp17, hpp4]
  rw [hm_eq] at h4
  refine ⟨a4 * (a17 * (a11 * (a3 * U))), h4, ?_, by omega⟩
  have hmul := Nat.mul_le_mul_left (a4 * a17 * a11 * a3) hrat
  have hlhs : a4 * a17 * a11 * a3 * (78 * M) = 78 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4) := by
    rw [← hm_eq]; ring
  have hrhs : a4 * a17 * a11 * a3 * (100 * U) = 100 * (a4 * (a17 * (a11 * (a3 * U)))) := by ring
  omega

lemma covBad_w4 {p4 e3 e11 e17 e4 : ℕ} (hp4 : p4 = 19 ∨ p4 = 23)
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he4 : 1 ≤ e4) :
    ∃ U4, CovBad (badOfP4 p4) (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4) U4 ∧
      78 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4) ≤ 100 * U4 ∧ 70000 ≤ U4 := by
  rcases hp4 with rfl | rfl
  · exact covBad_base_w4_aux (by decide) (by decide) (by decide) (covBad_of_check ok_cov_95931)
      bad_le_bad19 ok_mod_95931_3 ok_mod_95931_11 ok_mod_95931_17 ok_mod_95931_19
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he3 he11 he17 he4
  · exact covBad_base_w4_aux (by decide) (by decide) (by decide) (covBad_of_check ok_cov_116127)
      bad_le_bad23 ok_mod_116127_3 ok_mod_116127_11 ok_mod_116127_17 ok_mod_116127_23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) he3 he11 he17 he4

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


lemma ab_tail_step {w s p e a num den : ℕ}
    (hp : 1 < p) (ha : 1 < a) (hle : a ≤ p)
    (h : 2 * (w * p ^ e) * den < (s * powSum p e) * num) :
    2 * w * (den * (a - 1)) < s * (num * a) := by
  have hr := powSum_ratio_le (e := e) hp ha hle
  have hs_pos : 0 < s * num := by
    by_contra h0
    have h0' : s * num = 0 := by omega
    have hmul : (s * powSum p e) * num = (s * num) * powSum p e := by ring
    rw [hmul, h0', zero_mul] at h; omega
  have h1 : 2 * (w * p ^ e) * den * (a - 1) < (s * powSum p e) * num * (a - 1) :=
    Nat.mul_lt_mul_of_pos_right h (by omega)
  have h2 : (s * num) * (powSum p e * (a - 1)) < (s * num) * (p ^ e * a) :=
    Nat.mul_lt_mul_of_pos_left hr hs_pos
  have he1 : 2 * (w * p ^ e) * den * (a - 1) = (2 * w * (den * (a - 1))) * p ^ e := by ring
  have he2 : (s * powSum p e) * num * (a - 1) = (s * num) * (powSum p e * (a - 1)) := by ring
  have he3 : (s * num) * (p ^ e * a) = (s * (num * a)) * p ^ e := by ring
  have hlt : (2 * w * (den * (a - 1))) * p ^ e < (s * (num * a)) * p ^ e := by
    linarith only [h1, h2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hlt

/- ## Section 3: Generic exponent DFS + kernel certificates for `D6 ≥ 100` (small `w6`) and `E ∉ bad` -/

def P456_REST : List (ℕ × ℕ × ℕ) :=
  [(19, 23, 31), (19, 23, 37), (19, 23, 41), (19, 23, 43), (19, 23, 47), (19, 23, 53), (19, 23, 59),
   (19, 29, 31), (19, 29, 37), (19, 29, 41), (19, 29, 43),
   (19, 31, 37), (19, 31, 41), (19, 31, 43),
   (23, 29, 31)]

def P456_ALL : List (ℕ × ℕ × ℕ) := (19, 23, 29) :: P456_REST

def checkPowLoop (p bound tailMin tailNum tailDen : ℕ) (check9 : Bool)
    (cont : ℕ → ℕ → Bool) (w s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if Nat.ble bound (w * pe * tailMin) then true
    else
      let nw := w * pe
      let ns := s * sp
      if Nat.ble (2 * nw) ns then true
      else
        (if (check9 && Nat.beq (ns % 9) 0) || Nat.ble (ns * tailNum) (2 * nw * tailDen) then true
         else cont nw ns) &&
        checkPowLoop p bound tailMin tailNum tailDen check9 cont w s fuel (pe * p) (sp * p + 1)

lemma checkPowLoop_sound {p bound tailMin tailNum tailDen : ℕ} {check9 : Bool}
    {cont : ℕ → ℕ → Bool} {w s : ℕ} (hp : 1 ≤ p) :
    ∀ (fuel k : ℕ),
      checkPowLoop p bound tailMin tailNum tailDen check9 cont w s fuel (p ^ k) (powSum p k) = true →
      ∀ e, k ≤ e → w * p ^ e * tailMin < bound →
      s * powSum p e < 2 * (w * p ^ e) →
      (check9 = true → (s * powSum p e) % 9 ≠ 0) →
      2 * (w * p ^ e) * tailDen < (s * powSum p e) * tailNum →
      cont (w * p ^ e) (s * powSum p e) = true
  | 0, _, h, _, _, _, _, _, _ => by simp [checkPowLoop] at h
  | fuel + 1, k, h, e, hke, hlim, hdef, h9, htail => by
    simp only [checkPowLoop] at h
    have hlim_k : w * p ^ k * tailMin < bound :=
      lt_of_le_of_lt (Nat.mul_le_mul_right tailMin (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * (w * p ^ k) ≤ s * powSum p k
    · obtain ⟨d, rfl⟩ : ∃ d, e = k + d := ⟨e - k, by omega⟩
      have hbad := powSum_ge_ratio_step (w := w) (sw := s) (p := p) (e := k) hab_k d
      omega
    · rw [ble_false (by omega)] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e = k
      · subst heq
        have h1 := h.1
        have h9f : (check9 && Nat.beq ((s * powSum p e) % 9) 0) = false := by
          cases check9
          · rfl
          · simp [beq_false (h9 rfl)]
        have hf : ((check9 && Nat.beq ((s * powSum p e) % 9) 0) ||
            Nat.ble ((s * powSum p e) * tailNum) (2 * (w * p ^ e) * tailDen)) = false := by
          simp [h9f, ble_false htail]
        rw [hf] at h1; simpa using h1
      · have hnext : checkPowLoop p bound tailMin tailNum tailDen check9 cont w s fuel
            (p ^ (k + 1)) (powSum p (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkPowLoop_sound hp fuel (k + 1) hnext e (by omega) hlim hdef h9 htail

def checkTuple (bound tailBase : ℕ) (check9 : Bool) (leaf : ℕ → ℕ → Bool) (p4 p5 p6 : ℕ) : Bool :=
  let tMin6 := tailBase
  let tMin5 := p6 * tMin6
  let tMin4 := p5 * tMin5
  let tMin17 := p4 * tMin4
  let tMin11 := 17 * tMin17
  let tMin3 := 11 * tMin11
  let tNum6 := p6 + 2
  let tDen6 := p6 + 1
  let tNum5 := tNum6 * p6
  let tDen5 := tDen6 * (p6 - 1)
  let tNum4 := tNum5 * p5
  let tDen4 := tDen5 * (p5 - 1)
  let tNum17 := tNum4 * p4
  let tDen17 := tDen4 * (p4 - 1)
  let tNum11 := tNum17 * 17
  let tDen11 := tDen17 * 16
  let tNum3 := tNum11 * 11
  let tDen3 := tDen11 * 10
  checkPowLoop 3 bound tMin3 tNum3 tDen3 check9 (fun w1 s1 =>
    checkPowLoop 11 bound tMin11 tNum11 tDen11 check9 (fun w2 s2 =>
      checkPowLoop 17 bound tMin17 tNum17 tDen17 check9 (fun w3 s3 =>
        checkPowLoop p4 bound tMin4 tNum4 tDen4 check9 (fun w4 s4 =>
          checkPowLoop p5 bound tMin5 tNum5 tDen5 check9 (fun w5 s5 =>
            checkPowLoop p6 bound tMin6 tNum6 tDen6 check9 leaf w5 s5 10 p6 (p6 + 1)
          ) w4 s4 12 p5 (p5 + 1)
        ) w3 s3 12 p4 (p4 + 1)
      ) w2 s2 14 17 18
    ) w1 s1 16 11 12
  ) 1 1 30 27 40

lemma checkTuple_sound {bound tailBase : ℕ} {check9 : Bool} {leaf : ℕ → ℕ → Bool}
    {p4 p5 p6 p7 e3 e11 e17 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (_hp45 : p4 < p5) (_hp56 : p5 < p6) (hp67 : p6 + 2 ≤ p7)
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hlim : 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * tailBase < bound)
    (hdef1 : powSum 3 e3 < 2 * 3 ^ e3)
    (hdef2 : powSum 3 e3 * powSum 11 e11 < 2 * (3 ^ e3 * 11 ^ e11))
    (hdef3 : powSum 3 e3 * powSum 11 e11 * powSum 17 e17 < 2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17))
    (hdef4 : powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 <
      2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4))
    (hdef5 : powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 <
      2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5))
    (hdef6 : powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 <
      2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (h9 : check9 = true → ¬ 9 ∣ (powSum 3 e3 * powSum 11 e11 * powSum 17 e17 *
      powSum p4 e4 * powSum p5 e5 * powSum p6 e6))
    (hab : 2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7)
    (hchk : checkTuple bound tailBase check9 leaf p4 p5 p6 = true) :
    leaf (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
      (powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6) = true := by
  set w1 := 3 ^ e3
  set w2 := w1 * 11 ^ e11
  set w3 := w2 * 17 ^ e17
  set w4 := w3 * p4 ^ e4
  set w5 := w4 * p5 ^ e5
  set w6 := w5 * p6 ^ e6
  set s1 := powSum 3 e3
  set s2 := s1 * powSum 11 e11
  set s3 := s2 * powSum 17 e17
  set s4 := s3 * powSum p4 e4
  set s5 := s4 * powSum p5 e5
  set s6 := s5 * powSum p6 e6
  have hnot9_sub : ∀ {a b : ℕ}, (check9 = true → ¬ 9 ∣ a * b) → (check9 = true → a % 9 ≠ 0) := by
    intro a b h hc h0
    exact h hc (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b)
  have h9_6 : check9 = true → s6 % 9 ≠ 0 := fun hc h0 => h9 hc (Nat.dvd_of_mod_eq_zero h0)
  have h9_5 : check9 = true → s5 % 9 ≠ 0 := hnot9_sub h9
  have h9_4 : check9 = true → s4 % 9 ≠ 0 := fun hc h0 => h9 hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _)
  have h9_3 : check9 = true → s3 % 9 ≠ 0 := fun hc h0 => h9 hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have h9_2 : check9 = true → s2 % 9 ≠ 0 := fun hc h0 => h9 hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have h9_1 : check9 = true → s1 % 9 ≠ 0 := fun hc h0 => h9 hc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _) _) _)
  have htail6 : 2 * w6 * (p6 + 1) < s6 * (p6 + 2) := by
    have h0 := ab_tail_step (w := w6) (s := s6) (num := 1) (den := 1) hp7.one_lt (by omega : 1 < p6 + 2) hp67 (by simpa using hab)
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    simpa [ha] using h0
  have htail5 : 2 * w5 * ((p6 + 1) * (p6 - 1)) < s5 * ((p6 + 2) * p6) :=
    ab_tail_step hp6.one_lt hp6.one_lt le_rfl htail6
  have htail4 : 2 * w4 * ((p6 + 1) * (p6 - 1) * (p5 - 1)) < s4 * ((p6 + 2) * p6 * p5) :=
    ab_tail_step hp5.one_lt hp5.one_lt le_rfl htail5
  have htail3 : 2 * w3 * ((p6 + 1) * (p6 - 1) * (p5 - 1) * (p4 - 1)) < s3 * ((p6 + 2) * p6 * p5 * p4) :=
    ab_tail_step hp4.one_lt hp4.one_lt le_rfl htail4
  have htail2 : 2 * w2 * ((p6 + 1) * (p6 - 1) * (p5 - 1) * (p4 - 1) * 16) < s2 * ((p6 + 2) * p6 * p5 * p4 * 17) :=
    ab_tail_step (by decide : 1 < 17) (by decide : 1 < 17) le_rfl htail3
  have htail1 : 2 * w1 * ((p6 + 1) * (p6 - 1) * (p5 - 1) * (p4 - 1) * 16 * 10) < s1 * ((p6 + 2) * p6 * p5 * p4 * 17 * 11) :=
    ab_tail_step (by decide : 1 < 11) (by decide : 1 < 11) le_rfl htail2
  have hlim6 : w5 * p6 ^ e6 * tailBase < bound := hlim
  have hlim5 : w4 * p5 ^ e5 * (p6 * tailBase) < bound := by
    have h1 : p6 * tailBase ≤ p6 ^ e6 * tailBase := Nat.mul_le_mul_right tailBase (Nat.le_self_pow (by omega) p6)
    have h2 := Nat.mul_le_mul_left w5 h1
    linarith only [h2, hlim6, show w5 * (p6 * tailBase) = w4 * p5 ^ e5 * (p6 * tailBase) by ring,
      show w5 * (p6 ^ e6 * tailBase) = w5 * p6 ^ e6 * tailBase by ring]
  have hlim4 : w3 * p4 ^ e4 * (p5 * (p6 * tailBase)) < bound := by
    have h1 : p5 * (p6 * tailBase) ≤ p5 ^ e5 * (p6 * tailBase) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) p5)
    have h2 := Nat.mul_le_mul_left w4 h1
    linarith only [h2, hlim5, show w4 * (p5 * (p6 * tailBase)) = w3 * p4 ^ e4 * (p5 * (p6 * tailBase)) by ring,
      show w4 * (p5 ^ e5 * (p6 * tailBase)) = w4 * p5 ^ e5 * (p6 * tailBase) by ring]
  have hlim3 : w2 * 17 ^ e17 * (p4 * (p5 * (p6 * tailBase))) < bound := by
    have h1 : p4 * (p5 * (p6 * tailBase)) ≤ p4 ^ e4 * (p5 * (p6 * tailBase)) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) p4)
    have h2 := Nat.mul_le_mul_left w3 h1
    linarith only [h2, hlim4, show w3 * (p4 * (p5 * (p6 * tailBase))) = w2 * 17 ^ e17 * (p4 * (p5 * (p6 * tailBase))) by ring,
      show w3 * (p4 ^ e4 * (p5 * (p6 * tailBase))) = w3 * p4 ^ e4 * (p5 * (p6 * tailBase)) by ring]
  have hlim2 : w1 * 11 ^ e11 * (17 * (p4 * (p5 * (p6 * tailBase)))) < bound := by
    have h1 : 17 * (p4 * (p5 * (p6 * tailBase))) ≤ 17 ^ e17 * (p4 * (p5 * (p6 * tailBase))) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 17)
    have h2 := Nat.mul_le_mul_left w2 h1
    linarith only [h2, hlim3, show w2 * (17 * (p4 * (p5 * (p6 * tailBase)))) = w1 * 11 ^ e11 * (17 * (p4 * (p5 * (p6 * tailBase)))) by ring,
      show w2 * (17 ^ e17 * (p4 * (p5 * (p6 * tailBase)))) = w2 * 17 ^ e17 * (p4 * (p5 * (p6 * tailBase))) by ring]
  have hlim1 : 1 * 3 ^ e3 * (11 * (17 * (p4 * (p5 * (p6 * tailBase))))) < bound := by
    have h1 : 11 * (17 * (p4 * (p5 * (p6 * tailBase)))) ≤ 11 ^ e11 * (17 * (p4 * (p5 * (p6 * tailBase)))) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 11)
    have h2 := Nat.mul_le_mul_left w1 h1
    linarith only [h2, hlim2, show w1 * (11 * (17 * (p4 * (p5 * (p6 * tailBase))))) = 1 * 3 ^ e3 * (11 * (17 * (p4 * (p5 * (p6 * tailBase))))) by ring,
      show w1 * (11 ^ e11 * (17 * (p4 * (p5 * (p6 * tailBase))))) = w1 * 11 ^ e11 * (17 * (p4 * (p5 * (p6 * tailBase)))) by ring]
  simp only [checkTuple] at hchk
  have hs1 := checkPowLoop_sound (by decide : 1 ≤ 3) 30 3 (by simpa [powSum] using hchk) e3 he3 hlim1
    (by simpa using hdef1) (by simpa using h9_1) (by simpa using htail1)
  simp only [one_mul] at hs1
  have hs2 := checkPowLoop_sound (by decide : 1 ≤ 11) 16 1 (by simpa [powSum] using hs1) e11 he11 hlim2
    hdef2 h9_2 htail2
  have hs3 := checkPowLoop_sound (by decide : 1 ≤ 17) 14 1 (by simpa [powSum] using hs2) e17 he17 hlim3
    hdef3 h9_3 htail3
  have hs4 := checkPowLoop_sound hp4.pos 12 1 (by simpa [powSum] using hs3) e4 he4 hlim4
    hdef4 h9_4 htail4
  have hs5 := checkPowLoop_sound hp5.pos 12 1 (by simpa [powSum] using hs4) e5 he5 hlim5
    hdef5 h9_5 htail5
  exact checkPowLoop_sound hp6.pos 10 1 (by simpa [powSum] using hs5) e6 he6 hlim6 hdef6 h9_6 htail6

/- ### 3.1: `100 ≤ D6` for `w6 < LIM6` (`ok_w7h3h3_d6_small`) -/

def checkD6SmallAll : Bool :=
  P456_ALL.all fun (p4, p5, p6) =>
    checkTuple LIM6 1 false (fun w6 s6 => Nat.ble 100 (2 * w6 - s6)) p4 p5 p6

theorem ok_w7h3h3_d6_small : checkD6SmallAll = true := by decide +kernel

/- ### 3.2: Ruling out `E ∈ badOfP4 p4` (`ok_w7h3h3_bad_*`) -/

def checkBadE7Pow (bad : List ℕ) (w6 s6 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7) then true
    else if Nat.blt (2 * w6 * pe7) (s6 * s7p) then
      if Nat.beq ((s6 * s7p) % 9) 0 then true
      else !bad.any (fun b => Nat.beq (s6 * s7p - 2 * w6 * pe7) b)
    else
      checkBadE7Pow bad w6 s6 q fuel (pe7 * q) (s7p * q + 1)

def checkBadW6 (bad : List ℕ) (p6 w6 s6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let ok1 := bad.all fun E =>
      if Nat.ble s6 E || !Nat.beq ((s6 - E) % d6) 0 then true
      else
        let q := (s6 - E) / d6
        Nat.ble q p6 || Nat.ble LIMIT (w6 * q) || Nat.beq (q % 2) 0 ||
          Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
          Nat.beq ((s6 * (q + 1)) % 9) 0
    let ok2 :=
      if Nat.ble LIMIT (w6 * p6 * p6) || Nat.beq ((2 * w6) % d6) 0 then true
      else
        let q := (2 * w6) / d6
        if Nat.ble q p6 || Nat.ble LIMIT (w6 * q * q) then true
        else checkBadE7Pow bad w6 s6 q 10 (q * q) (q * q + q + 1)
    ok1 && ok2

def checkBadTuple (p4 p5 p6 : ℕ) : Bool :=
  let bad := if Nat.beq p4 19 then BAD19 else BAD23
  checkTuple LIMIT (p6 + 2) true (checkBadW6 bad p6) p4 p5 p6

theorem ok_w7h3h3_bad_1 : checkBadTuple 19 23 29 = true := by decide +kernel
theorem ok_w7h3h3_bad_rest : P456_REST.all (fun (p4, p5, p6) => checkBadTuple p4 p5 p6) = true := by decide +kernel

lemma checkBadE7Pow_sound {bad : List ℕ} : ∀ (fuel : ℕ) {w6 s6 q k : ℕ},
    1 ≤ q → checkBadE7Pow bad w6 s6 q fuel (q ^ k) (powSum q k) = true →
    ∀ e7, k ≤ e7 → w6 * q ^ e7 < LIMIT →
    2 * (w6 * q ^ e7) < s6 * powSum q e7 →
    (∀ j, j < e7 → s6 * powSum q j < 2 * (w6 * q ^ j)) →
    (s6 * powSum q e7) % 9 ≠ 0 →
    s6 * powSum q e7 - 2 * (w6 * q ^ e7) ∉ bad
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [checkBadE7Pow] at h
  | fuel + 1, w6, s6, q, k, hq1, h, e7, hke, hlim, hab, hdef_prev, h9 => by
    simp only [checkBadE7Pow] at h
    have hlim_k : w6 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e7 = k
    · subst heq
      have hblt : Nat.blt (2 * w6 * q ^ e7) (s6 * powSum q e7) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      rw [beq_false h9] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      have hmul : 2 * w6 * q ^ e7 = 2 * (w6 * q ^ e7) := by ring
      rw [hmul] at h
      intro hmem
      have hany : bad.any (fun b => Nat.beq (s6 * powSum q e7 - 2 * (w6 * q ^ e7)) b) = true :=
        List.any_eq_true.mpr ⟨_, hmem, by simp⟩
      rw [hany] at h; exact Bool.false_ne_true h.symm
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w6 * q ^ k) (s6 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkBadE7Pow bad w6 s6 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkBadE7Pow_sound fuel hq1 hnext e7 (by omega) hlim hab hdef_prev h9

lemma checkBadW6_sound {bad : List ℕ} {w6 s6 p6 p7 e7 H : ℕ}
    (hp7 : p7.Prime) (hp67 : p6 < p7) (hp7_7 : 7 < p7) (he7 : 1 ≤ e7)
    (hbad_pos : ∀ b ∈ bad, 0 < b) (hbad_le : ∀ b ∈ bad, b ≤ H) (hs6_H : H < s6)
    (hdef6 : s6 < 2 * w6) (hlim : w6 * p7 ^ e7 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7)
    (hdef_prev : ∀ j, j < e7 → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (h9 : (s6 * powSum p7 e7) % 9 ≠ 0)
    (hchk : checkBadW6 bad p6 w6 s6 = true) :
    s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) ∉ bad := by
  simp only [checkBadW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  by_cases he7_1 : e7 = 1
  · subst he7_1
    have hps1 : powSum p7 1 = p7 + 1 := by simp [powSum]
    rw [hps1] at h9 ⊢
    rw [pow_one] at hlim ⊢
    intro hmem
    set E := s6 * (p7 + 1) - 2 * (w6 * p7)
    have hE_pos : 0 < E := hbad_pos E hmem
    have hE_lt : E < s6 := lt_of_le_of_lt (hbad_le E hmem) hs6_H
    have hmul : d6 * p7 = s6 - E := by
      have : s6 + d6 = 2 * w6 := by omega
      have h1 : 2 * (w6 * p7) = s6 * p7 + d6 * p7 := by
        calc 2 * (w6 * p7) = (2 * w6) * p7 := by ring
          _ = (s6 + d6) * p7 := by rw [this]
          _ = s6 * p7 + d6 * p7 := by ring
      have h2 : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
      omega
    have hmod : (s6 - E) % d6 = 0 := by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p7 d6
    have hdiv : (s6 - E) / d6 = p7 := by rw [← hmul, Nat.mul_div_right p7 hd6_pos]
    have h1 := List.all_eq_true.mp hchk.1 E hmem
    have hc : (Nat.ble s6 E || !Nat.beq ((s6 - E) % d6) 0) = false := by
      simp [ble_false hE_lt, hmod]
    rw [hc] at h1; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at h1
    have hns := prime_not_dvd_small hp7 hp7_7
    have hbad : (Nat.ble p7 p6 || Nat.ble LIMIT (w6 * p7) || Nat.beq (p7 % 2) 0 ||
        Nat.beq (p7 % 3) 0 || Nat.beq (p7 % 5) 0 || Nat.beq (p7 % 7) 0 ||
        Nat.beq ((s6 * (p7 + 1)) % 9) 0) = false := by
      simp [ble_false hp67, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
        beq_false hns.2.2.1, beq_false hns.2.2.2, beq_false h9]
    rw [hbad] at h1; exact Bool.false_ne_true h1
  · have he7_2 : 2 ≤ e7 := by omega
    have huq : d6 * p7 < 2 * w6 ∧ 2 * w6 < d6 * (p7 + 1) :=
      unique_q_bounds hp7 he7_2 hdef6 hab (hdef_prev (e7 - 1) (by omega))
    obtain ⟨hmod_ne, hp7_eq⟩ := unique_q_eq hd6_pos huq.1 huq.2
    have hlim2 : w6 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p7 ^ e7 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp7.pos he7_2
      have h2 := Nat.mul_le_mul_left w6 h1
      linarith only [h2, hlim, show w6 * p7 * p7 = w6 * (p7 * p7) by ring]
    have hlim_p6 : w6 * p6 * p6 < LIMIT := by
      have h1 : p6 * p6 ≤ p7 * p7 := Nat.mul_le_mul (le_of_lt hp67) (le_of_lt hp67)
      have h2 := Nat.mul_le_mul_left w6 h1
      linarith only [h2, hlim2, show w6 * p6 * p6 = w6 * (p6 * p6) by ring, show w6 * p7 * p7 = w6 * (p7 * p7) by ring]
    have h2 := hchk.2
    have hf1 : (Nat.ble LIMIT (w6 * p6 * p6) || Nat.beq ((2 * w6) % d6) 0) = false := by
      simp [ble_false hlim_p6, beq_false hmod_ne]
    rw [hf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [← hp7_eq] at h2
    have hf2 : (Nat.ble p7 p6 || Nat.ble LIMIT (w6 * p7 * p7)) = false := by
      simp [ble_false hp67, ble_false hlim2]
    rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkBadE7Pow bad w6 s6 p7 10 (p7 ^ 2) (powSum p7 2) = true := by
      have ha : p7 ^ 2 = p7 * p7 := by ring
      have hb : powSum p7 2 = p7 * p7 + p7 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkBadE7Pow_sound 10 hp7.pos hstart e7 he7_2 hlim hab hdef_prev h9

/- ## Section 4: Prime-tuple classification `(p4, p5, p6) ∈ P456_ALL` and main assembly -/

lemma classify_p456 {p4 p5 p6 p7 e3 e11 e17 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_lo : 19 ≤ p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hab : 2 * (3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      powSum 3 e3 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) :
    (p4, p5, p6) ∈ P456_ALL := by
  have hlim4 : ∀ {a4 a5 a6 a7 : ℕ}, 1 < a4 → 1 < a5 → 1 < a6 → 1 < a7 →
      a4 ≤ p4 → a5 ≤ p5 → a6 ≤ p6 → a7 ≤ p7 →
      640 * (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1) < 561 * a4 * a5 * a6 * a7 := by
    intro a4 a5 a6 a7 ha4 ha5 ha6 ha7 h4 h5 h6 h7
    have t7 := ab_tail_step (num := 1) (den := 1) hp7.one_lt ha7 h7 (by simpa using hab)
    have t6 := ab_tail_step hp6.one_lt ha6 h6 t7
    have t5 := ab_tail_step hp5.one_lt ha5 h5 t6
    have t4 := ab_tail_step hp4.one_lt ha4 h4 t5
    have t3 := ab_tail_step (by decide : 1 < 17) (by decide : 1 < 17) le_rfl t4
    have t2 := ab_tail_step (by decide : 1 < 11) (by decide : 1 < 11) le_rfl t3
    have t1 := ab_tail_step (w := 1) (s := 1) (by decide : 1 < 3) (by decide : 1 < 3) le_rfl (by simpa using t2)
    have hpow0 : (1 : ℕ) = 1 := rfl
    have hlhs : 2 * 1 * (1 * (a7 - 1) * (a6 - 1) * (a5 - 1) * (a4 - 1) * (17 - 1) * (11 - 1) * (3 - 1)) =
        640 * (a4 - 1) * (a5 - 1) * (a6 - 1) * (a7 - 1) := by ring
    have hrhs : 1 * (1 * a7 * a6 * a5 * a4 * 17 * 11 * 3) = 561 * a4 * a5 * a6 * a7 := by ring
    have t1' : 2 * 1 * (1 * (a7 - 1) * (a6 - 1) * (a5 - 1) * (a4 - 1) * (17 - 1) * (11 - 1) * (3 - 1)) <
        1 * (1 * a7 * a6 * a5 * a4 * 17 * 11 * 3) := by simpa using t1
    omega
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hp4_lt29 : p4 < 29 := by
    by_contra hge
    have hbad := hlim4 (a4 := 29) (a5 := 31) (a6 := 33) (a7 := 35) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    norm_num at hbad
  have hp4_or : p4 = 19 ∨ p4 = 23 := by
    interval_cases p4 <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp4 (by decide)
  rcases hp4_or with rfl | rfl
  · have hp5_lt37 : p5 < 37 := by
      by_contra hge
      have hp6_41 : 41 ≤ p6 := by
        by_contra hlt; have : p6 = 39 := by omega
        subst this; exact absurd hp6 (by decide)
      have hbad := hlim4 (a4 := 19) (a5 := 37) (a6 := 41) (a7 := 43) (by decide) (by decide) (by decide) (by decide)
        le_rfl (by omega) hp6_41 (by omega)
      norm_num at hbad
    have hp5_or : p5 = 23 ∨ p5 = 29 ∨ p5 = 31 := by
      interval_cases p5 <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | exact absurd hp5 (by decide)
    rcases hp5_or with rfl | rfl | rfl
    · have hp6_lt61 : p6 < 61 := by
        by_contra hge
        have hbad := hlim4 (a4 := 19) (a5 := 23) (a6 := 61) (a7 := 63) (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl (by omega) (by omega)
        norm_num at hbad
      interval_cases p6 <;> first | decide | exact absurd hp6 (by decide)
    · have hp6_lt47 : p6 < 47 := by
        by_contra hge
        have hbad := hlim4 (a4 := 19) (a5 := 29) (a6 := 47) (a7 := 49) (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl (by omega) (by omega)
        norm_num at hbad
      interval_cases p6 <;> first | decide | exact absurd hp6 (by decide)
    · have hp6_lt47 : p6 < 47 := by
        by_contra hge
        have hbad := hlim4 (a4 := 19) (a5 := 31) (a6 := 47) (a7 := 49) (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl (by omega) (by omega)
        norm_num at hbad
      interval_cases p6 <;> first | decide | exact absurd hp6 (by decide)
  · have hp5_lt31 : p5 < 31 := by
      by_contra hge
      have hp6_37 : 37 ≤ p6 := by
        by_contra hlt; have : p6 = 33 ∨ p6 = 35 := by omega
        rcases this with h | h <;> (subst h; exact absurd hp6 (by decide))
      have hp7_41 : 41 ≤ p7 := by
        by_contra hlt; have : p7 = 39 := by omega
        subst this; exact absurd hp7 (by decide)
      have hbad := hlim4 (a4 := 23) (a5 := 31) (a6 := 37) (a7 := 41) (by decide) (by decide) (by decide) (by decide)
        le_rfl (by omega) hp6_37 hp7_41
      norm_num at hbad
    have hp5_29 : p5 = 29 := by
      interval_cases p5 <;> first | rfl | exact absurd hp5 (by decide)
    subst hp5_29
    have hp6_lt37 : p6 < 37 := by
      by_contra hge
      have hp7_41 : 41 ≤ p7 := by
        by_contra hlt; have : p7 = 39 := by omega
        subst this; exact absurd hp7 (by decide)
      have hbad := hlim4 (a4 := 23) (a5 := 29) (a6 := 37) (a7 := 41) (by decide) (by decide) (by decide) (by decide)
        le_rfl le_rfl (by omega) hp7_41
      norm_num at hbad
    have hp6_31 : p6 = 31 := by
      interval_cases p6 <;> first | rfl | exact absurd hp6 (by decide)
    subst hp6_31; decide

lemma main_factored {n e3 e11 e17 p4 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_lo : 19 ≤ p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) :
    n.Pseudoperfect := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have h67 : p6 + 2 ≤ p7 := by omega
  set w1 := 3 ^ e3
  set w2 := w1 * 11 ^ e11
  set w3 := w2 * 17 ^ e17
  set w4 := w3 * p4 ^ e4
  set w5 := w4 * p5 ^ e5
  set w6 := w5 * p6 ^ e6
  set s1 := powSum 3 e3
  set s2 := s1 * powSum 11 e11
  set s3 := s2 * powSum 17 e17
  set s4 := s3 * powSum p4 e4
  set s5 := s4 * powSum p5 e5
  set s6 := s5 * powSum p6 e6
  have hw1_pos : 0 < w1 := pow_pos (by decide) e3
  have hw2_pos : 0 < w2 := Nat.mul_pos hw1_pos (pow_pos (by decide) e11)
  have hw3_pos : 0 < w3 := Nat.mul_pos hw2_pos (pow_pos (by decide) e17)
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos hp4.pos e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop12 : Nat.Coprime w1 (11 ^ e11) := coprime_pow_of_lt Nat.prime_three (by decide) (by decide)
  have hcop23 : Nat.Coprime w2 (17 ^ e17) :=
    Nat.Coprime.mul_left (coprime_pow_of_lt Nat.prime_three (by decide) (by decide))
      (coprime_pow_of_lt (by decide) (by decide) (by decide))
  have hcop34p : Nat.Coprime w3 p4 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp4 (by omega))
      (coprime_pow_prime_of_lt (by decide) hp4 (by omega)))
      (coprime_pow_prime_of_lt (by decide) hp4 (by omega))
  have hcop34 : Nat.Coprime w3 (p4 ^ e4) := hcop34p.pow_right e4
  have hcop45p : Nat.Coprime w4 p5 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp5 (by omega))
      (coprime_pow_prime_of_lt (by decide) hp5 (by omega)))
      (coprime_pow_prime_of_lt (by decide) hp5 (by omega)))
      (coprime_pow_prime_of_lt hp4 hp5 hp45)
  have hcop45 : Nat.Coprime w4 (p5 ^ e5) := hcop45p.pow_right e5
  have hcop56p : Nat.Coprime w5 p6 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp6 (by omega))
      (coprime_pow_prime_of_lt (by decide) hp6 (by omega)))
      (coprime_pow_prime_of_lt (by decide) hp6 (by omega)))
      (coprime_pow_prime_of_lt hp4 hp6 (by omega)))
      (coprime_pow_prime_of_lt hp5 hp6 hp56)
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp7 (by omega))
      (coprime_pow_prime_of_lt (by decide) hp7 (by omega)))
      (coprime_pow_prime_of_lt (by decide) hp7 (by omega)))
      (coprime_pow_prime_of_lt hp4 hp7 (by omega)))
      (coprime_pow_prime_of_lt hp5 hp7 (by omega)))
      (coprime_pow_prime_of_lt hp6 hp7 hp67)
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hsig1 : sigma 1 w1 = s1 := (powSum_eq_sigma Nat.prime_three e3).symm
  have hsig2 : sigma 1 w2 = s2 := by dsimp only [w2, s2]; rw [sigma_mul_coprime hcop12, hsig1, powSum_eq_sigma (by decide)]
  have hsig3 : sigma 1 w3 = s3 := by dsimp only [w3, s3]; rw [sigma_mul_coprime hcop23, hsig2, powSum_eq_sigma (by decide)]
  have hsig4 : sigma 1 w4 = s4 := by dsimp only [w4, s4]; rw [sigma_mul_coprime hcop34, hsig3, powSum_eq_sigma hp4]
  have hsig5 : sigma 1 w5 = s5 := by dsimp only [w5, s5]; rw [sigma_mul_coprime hcop45, hsig4, powSum_eq_sigma hp5]
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig_n : sigma 1 n = s6 * powSum p7 e7 := by rw [hn_eq, sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (by omega) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef1 : s1 < 2 * w1 := by
    rw [← hsig1]; exact hdef_of_fac hw1_pos
      (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_pow (by decide : 1 < 11) he11) (hgt1_pow (by decide : 1 < 17) he17))
        (hgt1_pow hp4.one_lt he4)) (hgt1_pow hp5.one_lt he5)) (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef2 : s2 < 2 * w2 := by
    rw [← hsig2]; exact hdef_of_fac hw2_pos
      (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_pow (by decide : 1 < 17) he17) (hgt1_pow hp4.one_lt he4))
        (hgt1_pow hp5.one_lt he5)) (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef3 : s3 < 2 * w3 := by
    rw [← hsig3]; exact hdef_of_fac hw3_pos
      (hgt1_mul (hgt1_mul (hgt1_mul (hgt1_pow hp4.one_lt he4) (hgt1_pow hp5.one_lt he5))
        (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef4 : s4 < 2 * w4 := by
    rw [← hsig4]; exact hdef_of_fac hw4_pos
      (hgt1_mul (hgt1_mul (hgt1_pow hp5.one_lt he5) (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]; exact hdef_of_fac hw5_pos
      (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]; exact hdef_of_fac hw6_pos (hgt1_pow hp7.one_lt he7) hn_eq
  have hdef_prev7 : ∀ j, j < e7 → s6 * powSum p7 j < 2 * (w6 * p7 ^ j) := by
    intro j hj
    have hcopj : Nat.Coprime w6 (p7 ^ j) := hcop67p.pow_right j
    have hsigj : sigma 1 (w6 * p7 ^ j) = s6 * powSum p7 j := by
      rw [sigma_mul_coprime hcopj, hsig6, powSum_eq_sigma hp7]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w6 * p7 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w6 (Nat.pow_dvd_pow p7 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp7.one_lt hj) hw6_pos
  have hab_raw : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n
      unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rwa [hsig_n, hn_eq] at h2n
  have hp456_mem : (p4, p5, p6) ∈ P456_ALL := classify_p456 hp4 hp5 hp6 hp7 hp4_lo hp45 hp56 hp67 hab_raw
  have hp4_or : p4 = 19 ∨ p4 = 23 := by
    simp only [P456_ALL, P456_REST, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp456_mem
    rcases hp456_mem with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|
      ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> tauto
  have hp5_le31 : p5 ≤ 31 := by
    simp only [P456_ALL, P456_REST, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp456_mem
    rcases hp456_mem with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|
      ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega
  have hp6_le59 : p6 ≤ 59 := by
    simp only [P456_ALL, P456_REST, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp456_mem
    rcases hp456_mem with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|
      ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  obtain ⟨U4, hcov4, hrat4, hU4_lo⟩ := covBad_w4 hp4_or he3 he11 he17 he4
  have hH_le : HOfP4 p4 ≤ 35 := HOfP4_le35 p4
  have hstep5 : (4 + 1) * p5 + HOfP4 p4 ≤ U4 := by omega
  have hcov5 := covBad_lift_new_prime_pow hp5 hw4_pos hcop45p hcov4 (bad_le_of_p4 p4) (bad_run_of_p4 p4) hstep5 e5
  set U5 := p5 ^ e5 * U4
  have hrat5 : 78 * w5 ≤ 100 * U5 := by
    change 78 * w4 ≤ 100 * U4 at hrat4
    have h1 := Nat.mul_le_mul_left (p5 ^ e5) hrat4
    change 78 * (w4 * p5 ^ e5) ≤ 100 * (p5 ^ e5 * U4)
    linarith only [h1, show p5 ^ e5 * (78 * w4) = 78 * (w4 * p5 ^ e5) by ring,
      show p5 ^ e5 * (100 * U4) = 100 * (p5 ^ e5 * U4) by ring]
  have hU5_lo : 70000 ≤ U5 := le_trans hU4_lo (Nat.le_mul_of_pos_left U4 (pow_pos hp5.pos e5))
  have hstep6 : (4 + 1) * p6 + HOfP4 p4 ≤ U5 := by omega
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 (bad_le_of_p4 p4) (bad_run_of_p4 p4) hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 78 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    change 78 * (w5 * p6 ^ e6) ≤ 100 * (p6 ^ e6 * U5)
    linarith only [h1, show p6 ^ e6 * (78 * w5) = 78 * (w5 * p6 ^ e6) by ring,
      show p6 ^ e6 * (100 * U5) = 100 * (p6 ^ e6 * U5) by ring]
  have hw6_ge : 10000 ≤ w6 := by
    have h1 : 27 * 11 * 17 ≤ w3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) he3)
        (Nat.le_self_pow (by omega) 11)) (Nat.le_self_pow (by omega) 17)
    have h2 : w3 * 19 ≤ w6 := by
      dsimp only [w6, w5, w4]
      calc w3 * 19 ≤ w3 * p4 ^ e4 := Nat.mul_le_mul_left w3 (le_trans hp4_lo (Nat.le_self_pow (by omega) p4))
        _ ≤ w3 * p4 ^ e4 * p5 ^ e5 := Nat.le_mul_of_pos_right _ (pow_pos hp5.pos e5)
        _ ≤ w3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.le_mul_of_pos_right _ (pow_pos hp6.pos e6)
    omega
  have hstep7 : (4 + 1) * p7 + HOfP4 p4 ≤ U6 := by
    by_cases hbig : LIM6 ≤ w6
    · have hw6p7 : w6 * p7 < LIMIT :=
        lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7)) (by rwa [← hn_eq])
      have h1 : LIM6 * p7 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_right p7 hbig) hw6p7
      dsimp [LIM6, LIMIT] at h1 hbig
      omega
    · have hchk_d6 := List.all_eq_true.mp ok_w7h3h3_d6_small (p4, p5, p6) hp456_mem
      have hlim_sm : 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * 1 < LIM6 := by
        dsimp only [w6, w5, w4, w3, w2, w1] at hbig; omega
      have hd6_b := checkTuple_sound hp4 hp5 hp6 hp7 hp45 hp56 h67 he3 he11 he17 he4 he5 he6
        hlim_sm hdef1 hdef2 hdef3 hdef4 hdef5 hdef6 (fun h => Bool.false_ne_true h |>.elim) hab_raw hchk_d6
      have hd6_100 : 100 ≤ 2 * w6 - s6 := Nat.ble_eq.mp hd6_b
      have hab1 := ab_tail1 hp7.one_lt hp7.one_lt le_rfl hab_raw
      have ht1 := d_bound_tail1 hdef6 (by omega) hab1
      have h1 : 100 * (p7 - 1) ≤ (2 * w6 - s6) * (p7 - 1) := Nat.mul_le_mul_right _ hd6_100
      omega
  have hcov_n := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 (bad_le_of_p4 p4) (bad_run_of_p4 p4) hstep7 e7
  rw [← hn_eq] at hcov_n
  set Un := p7 ^ e7 * U6
  have hrat_n : 78 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    rw [hn_eq]
    change 78 * (w6 * p7 ^ e7) ≤ 100 * (p7 ^ e7 * U6)
    linarith only [h1, show p7 ^ e7 * (78 * w6) = 78 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * (p7 ^ e7 * U6) by ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp7 (by omega) he7 (by rwa [hsig6]) hcop67
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ badOfP4 p4 := by
    intro hmem
    have hE_eq : E = s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have hnot9_E : ¬ 9 ∣ E := by
      unfold badOfP4 at hmem
      split_ifs at hmem
      · simp only [BAD19, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
      · simp only [BAD23, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
    have h9n : 9 ∣ n := by
      rw [hn_eq]
      have h93 : 9 ∣ 3 ^ e3 := by
        have : 3 ^ 2 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 (by omega)
        simpa using this
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h93 _) _) _) _) _) _
    have hnot9_sn : ¬ 9 ∣ s6 * powSum p7 e7 := by
      intro h9s
      have h9E' : 9 ∣ E := by
        rw [hE_eq]; rw [← hn_eq]; exact Nat.dvd_sub h9s (dvd_mul_of_dvd_right h9n 2)
      exact hnot9_E h9E'
    have hnot9_s6 : ¬ 9 ∣ s6 := fun h => hnot9_sn (dvd_mul_of_dvd_left h _)
    have hchk_bad : checkBadTuple p4 p5 p6 = true := by
      rcases List.mem_cons.mp hp456_mem with h1 | hrest
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        exact ok_w7h3h3_bad_1
      · exact List.all_eq_true.mp ok_w7h3h3_bad_rest (p4, p5, p6) hrest
    have hbad_eq : (if Nat.beq p4 19 then BAD19 else BAD23) = badOfP4 p4 := by
      unfold badOfP4; rcases hp4_or with rfl | rfl <;> rfl
    simp only [checkBadTuple, hbad_eq] at hchk_bad
    have hlim_t : 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (le_trans h67 (Nat.le_self_pow (n := e7) (by omega) p7))) (by rwa [← hn_eq])
    have hw6_chk := checkTuple_sound hp4 hp5 hp6 hp7 hp45 hp56 h67 he3 he11 he17 he4 he5 he6
      hlim_t hdef1 hdef2 hdef3 hdef4 hdef5 hdef6 (fun _ => hnot9_s6) hab_raw hchk_bad
    have hbad_pos : ∀ b ∈ badOfP4 p4, 0 < b := by
      unfold badOfP4; split_ifs <;> intro b hb
      · simp only [BAD19, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · simp only [BAD23, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hs6_H : HOfP4 p4 < s6 := by
      have h1 : 40 ≤ s1 := le_trans (by decide : 40 ≤ powSum 3 3) (powSum_mono_right (by decide) he3)
      have h2 : s1 ≤ s6 := by
        dsimp only [s6, s5, s4, s3, s2]
        calc s1 ≤ s1 * powSum 11 e11 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
          _ ≤ s1 * powSum 11 e11 * powSum 17 e17 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
          _ ≤ s1 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
          _ ≤ s1 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
          _ ≤ s1 * powSum 11 e11 * powSum 17 e17 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 :=
              Nat.le_mul_of_pos_right _ (powSum_pos _ _)
      omega
    have hres := checkBadW6_sound hp7 hp67 (by omega) he7 hbad_pos (bad_le_of_p4 p4) hs6_H
      hdef6 (by rwa [← hn_eq]) hab_raw hdef_prev7 (fun h0 => hnot9_sn (Nat.dvd_of_mod_eq_zero h0)) hw6_chk
    exact hres (hE_eq ▸ hmem)
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by omega, hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1.H3 := by
  intro n hsize hodd hab_n hprim hcard hnot5 hnot7 h11 he3 hnot13 h17
  have hn_ne0 : n ≠ 0 := hab_n.pos.ne'
  have h3 : 3 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn_ne0).mpr (by omega : 1 ≤ n.factorization 3) |>
    fun h => by simpa using h
  have hlen : n.primeFactors.sort.length = 7 := by rw [Finset.length_sort]; exact hcard
  have hpw := n.primeFactors.sortedLT_sort.pairwise
  have hmem_iff : ∀ x, x ∈ n.primeFactors.sort ↔ x ∈ n.primeFactors := fun x => Finset.mem_sort _
  have h3m : 3 ∈ n.primeFactors.sort := (hmem_iff 3).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn_ne0⟩)
  have h11m : 11 ∈ n.primeFactors.sort := (hmem_iff 11).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h11, hn_ne0⟩)
  have h17m : 17 ∈ n.primeFactors.sort := (hmem_iff 17).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h17, hn_ne0⟩)
  match hsort : n.primeFactors.sort with
  | [q1, q2, q3, p4, p5, p6, p7] =>
    rw [hsort] at hpw h3m h11m h17m
    have hmem_pf : ∀ x ∈ ([q1, q2, q3, p4, p5, p6, p7] : List ℕ), x ∈ n.primeFactors := fun x hx =>
      (hmem_iff x).mp (hsort ▸ hx)
    have hprop : ∀ x ∈ ([q1, q2, q3, p4, p5, p6, p7] : List ℕ),
        x.Prime ∧ x % 2 = 1 ∧ x ≠ 5 ∧ x ≠ 7 ∧ x ≠ 13 := by
      intro x hx
      have hpf := hmem_pf x hx
      have hxp := Nat.prime_of_mem_primeFactors hpf
      have hxd := Nat.dvd_of_mem_primeFactors hpf
      have hxodd : Odd x := hodd.of_dvd_nat hxd
      refine ⟨hxp, Nat.odd_iff.mp hxodd, fun h => hnot5 (h ▸ hxd), fun h => hnot7 (h ▸ hxd), fun h => hnot13 (h ▸ hxd)⟩
    have hpw1 := (List.pairwise_cons.mp hpw)
    have hpw2 := (List.pairwise_cons.mp hpw1.2)
    have hpw3 := (List.pairwise_cons.mp hpw2.2)
    have hpw4 := (List.pairwise_cons.mp hpw3.2)
    have hpw5 := (List.pairwise_cons.mp hpw4.2)
    have hpw6 := (List.pairwise_cons.mp hpw5.2)
    have hq12 : q1 < q2 := hpw1.1 q2 (by simp)
    have hq23 : q2 < q3 := hpw2.1 q3 (by simp)
    have hq34 : q3 < p4 := hpw3.1 p4 (by simp)
    have hp45 : p4 < p5 := hpw4.1 p5 (by simp)
    have hp56 : p5 < p6 := hpw5.1 p6 (by simp)
    have hp67 : p6 < p7 := hpw6.1 p7 (by simp)
    have hq1_p := hprop q1 (by simp)
    have hq2_p := hprop q2 (by simp)
    have hq3_p := hprop q3 (by simp)
    have hp4_p := hprop p4 (by simp)
    have hp5_p := hprop p5 (by simp)
    have hp6_p := hprop p6 (by simp)
    have hp7_p := hprop p7 (by simp)
    have hq1_3 : q1 = 3 := by
      have hle : q1 ≤ 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m
        rcases h3m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have hge : 3 ≤ q1 := by have := hq1_p.1.two_le; omega
      omega
    subst hq1_3
    have hq2_11 : q2 = 11 := by
      have hle : q2 ≤ 11 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h11m
        rcases h11m with h|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      interval_cases q2 <;> first | rfl | omega | exact absurd hq2_p.1 (by decide)
    subst hq2_11
    have hq3_17 : q3 = 17 := by
      have hle : q3 ≤ 17 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h17m
        rcases h17m with h|h|rfl|rfl|rfl|rfl|rfl <;> omega
      interval_cases q3 <;> first | rfl | omega | exact absurd hq3_p.1 (by decide)
    subst hq3_17
    have hp4_lo : 19 ≤ p4 := by omega
    have hpf_eq : n.primeFactors = ({3, 11, 17, p4, p5, p6, p7} : Finset ℕ) := by
      have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
      rw [h1, hsort]; ext x; simp
    set e3 := n.factorization 3
    set e11 := n.factorization 11
    set e17 := n.factorization 17
    set e4 := n.factorization p4
    set e5 := n.factorization p5
    set e6 := n.factorization p6
    set e7 := n.factorization p7
    have he11 : 1 ≤ e11 := (by decide : Nat.Prime 11).factorization_pos_of_dvd hn_ne0 h11
    have he17 : 1 ≤ e17 := (by decide : Nat.Prime 17).factorization_pos_of_dvd hn_ne0 h17
    have he4 : 1 ≤ e4 := hp4_p.1.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p4 (by simp)))
    have he5 : 1 ≤ e5 := hp5_p.1.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p5 (by simp)))
    have he6 : 1 ≤ e6 := hp6_p.1.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p6 (by simp)))
    have he7 : 1 ≤ e7 := hp7_p.1.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p7 (by simp)))
    have hn_eq : n = 3 ^ e3 * 11 ^ e11 * 17 ^ e17 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have hf := Nat.prod_factorization_pow_eq_self hn_ne0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton] at hf
      dsimp [e3, e11, e17, e4, e5, e6, e7]
      linarith only [hf, show 3 ^ n.factorization 3 * (11 ^ n.factorization 11 * (17 ^ n.factorization 17 *
        (p4 ^ n.factorization p4 * (p5 ^ n.factorization p5 * (p6 ^ n.factorization p6 * p7 ^ n.factorization p7))))) =
        3 ^ n.factorization 3 * 11 ^ n.factorization 11 * 17 ^ n.factorization 17 *
          p4 ^ n.factorization p4 * p5 ^ n.factorization p5 * p6 ^ n.factorization p6 * p7 ^ n.factorization p7 by ring]
    exact main_factored hsize hab_n hprim he3 he11 he17 he4 he5 he6 he7
      hp4_p.1 hp5_p.1 hp6_p.1 hp7_p.1 hp4_lo hp45 hp56 hp67 hn_eq
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hsort] at hlen

end OMA.OddWeirdW7H3H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.OddWeirdW7H3H3.main
