import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1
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

namespace OMA.OddWeirdW6H2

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


def BAD_A : List ℕ := [2, 7, 11, 22]
def BAD_29 : List ℕ := [2, 7, 11, 22, 36]
def BAD_31 : List ℕ := [2, 7, 11, 22, 67]

lemma ok_props_badA : checkBadProps BAD_A 22 1 = true := by decide
lemma bad_le_badA : ∀ b ∈ BAD_A, b ≤ 22 := (checkBadProps_sound ok_props_badA).1
lemma bad_run_badA : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD_A := (checkBadProps_sound ok_props_badA).2

lemma ok_props_bad29 : checkBadProps BAD_29 36 1 = true := by decide
lemma bad_le_bad29 : ∀ b ∈ BAD_29, b ≤ 36 := (checkBadProps_sound ok_props_bad29).1
lemma bad_run_bad29 : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD_29 := (checkBadProps_sound ok_props_bad29).2

lemma ok_props_bad31 : checkBadProps BAD_31 67 1 = true := by decide
lemma bad_le_bad31 : ∀ b ∈ BAD_31, b ≤ 67 := (checkBadProps_sound ok_props_bad31).1
lemma bad_run_bad31 : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD_31 := (checkBadProps_sound ok_props_bad31).2

def badOfP3 (p3 : ℕ) : List ℕ :=
  if p3 = 29 then BAD_29 else if p3 = 31 then BAD_31 else BAD_A

def HOfP3 (p3 : ℕ) : ℕ :=
  if p3 = 29 then 36 else if p3 = 31 then 67 else 22

lemma bad_le_of_p3 (p3 : ℕ) : ∀ b ∈ badOfP3 p3, b ≤ HOfP3 p3 := by
  unfold badOfP3 HOfP3
  split_ifs
  · exact bad_le_bad29
  · exact bad_le_bad31
  · exact bad_le_badA

lemma bad_run_of_p3 (p3 : ℕ) : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ badOfP3 p3 := by
  unfold badOfP3
  split_ifs
  · exact bad_run_bad29
  · exact bad_run_bad31
  · exact bad_run_badA

lemma HOfP3_le67 (p3 : ℕ) : HOfP3 p3 ≤ 67 := by
  unfold HOfP3; split_ifs <;> omega

lemma ok_cov_2475 : checkCovBad BAD_A 22 2475 79 [1, 3, 5, 9, 11, 15, 25, 33] [45, 55, 75, 99, 165, 225, 275, 495, 825] = true := by decide +kernel
lemma ok_cov_2925 : checkCovBad BAD_A 22 2925 98 [1, 3, 5, 9, 13, 15, 25, 39] [45, 65, 75, 117, 195, 225, 325, 585, 975] = true := by decide +kernel
lemma ok_cov_3825 : checkCovBad BAD_A 22 3825 108 [1, 3, 5, 9, 15, 17, 25, 45] [51, 75, 85, 153, 225, 255, 425, 765, 1275] = true := by decide +kernel
lemma ok_cov_4275 : checkCovBad BAD_A 22 4275 110 [1, 3, 5, 9, 15, 19, 25, 45] [57, 75, 95, 171, 225, 285, 475, 855, 1425] = true := by decide +kernel
lemma ok_cov_5175 : checkCovBad BAD_A 22 5175 103 [1, 3, 5, 9, 15, 23, 25, 45] [69, 75, 115, 207, 225, 345, 575, 1035, 1725] = true := by decide +kernel
lemma ok_cov_6525 : checkCovBad BAD_29 36 6525 170 [1, 3, 5, 9, 15, 25, 29, 45, 75] [87, 145, 225, 261, 435, 725, 1305, 2175] = true := by decide +kernel
lemma ok_cov_6975 : checkCovBad BAD_31 67 6975 234 [1, 3, 5, 9, 15, 25, 31, 45, 75, 93] [155, 225, 279, 465, 775, 1395, 2325] = true := by decide +kernel

lemma ok_mod_2475_5 : checkModCover 2475 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_2475_11 : checkModCover 2475 11 18 [1, 3, 5, 9] = true := by decide +kernel
lemma ok_mod_2925_5 : checkModCover 2925 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_2925_13 : checkModCover 2925 13 33 [1, 3, 5, 9, 15] = true := by decide +kernel
lemma ok_mod_3825_5 : checkModCover 3825 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_3825_17 : checkModCover 3825 17 33 [1, 3, 5, 9, 15] = true := by decide +kernel
lemma ok_mod_4275_5 : checkModCover 4275 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_4275_19 : checkModCover 4275 19 58 [1, 3, 5, 9, 15, 25] = true := by decide +kernel
lemma ok_mod_5175_5 : checkModCover 5175 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_5175_23 : checkModCover 5175 23 58 [1, 3, 5, 9, 15, 25] = true := by decide +kernel
lemma ok_mod_6525_5 : checkModCover 6525 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_6525_29 : checkModCover 6525 29 103 [1, 3, 5, 9, 15, 25, 45] = true := by decide +kernel
lemma ok_mod_6975_5 : checkModCover 6975 5 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_6975_31 : checkModCover 6975 31 58 [1, 3, 5, 9, 15, 25] = true := by decide +kernel

lemma covBad_base_225_mul {bad : List ℕ} {p3 M U H MBp : ℕ} {bfp : List ℕ} {e5 e3' : ℕ}
    (hp3 : p3.Prime) (hM : M = 9 * 5 ^ 2 * p3) (hM_pos : 0 < M)
    (hcov : CovBad bad M U) (hbad_le : ∀ b ∈ bad, b ≤ H)
    (hmod5 : checkModCover M 5 13 [1, 3, 9] = true)
    (hmodp : checkModCover M p3 MBp bfp = true)
    (hstep5 : 5 * (H + 1) + 13 ≤ U + 1)
    (hstepp : p3 * (H + 1) + MBp ≤ U + 1)
    (hrat : 80 * M ≤ 100 * U)
    (he5 : 2 ≤ e5) (he3' : 1 ≤ e3') :
    ∃ U3, CovBad bad (9 * 5 ^ e5 * p3 ^ e3') U3 ∧
      80 * (9 * 5 ^ e5 * p3 ^ e3') ≤ 100 * U3 := by
  have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five hM_pos hcov
    hbad_le (checkModCover_sound hmod5) hstep5 (e5 - 2)
  have h2 := covBad_lift_same_prime_pow_of_check hp3
    (Nat.mul_pos hM_pos (pow_pos (by decide : 0 < 5) (e5 - 2))) h1
    hbad_le (modCover_mul_right (checkModCover_sound hmodp) (5 ^ (e5 - 2)))
    (by
      have hle : U ≤ 5 ^ (e5 - 2) * U := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 5) _)
      omega) (e3' - 1)
  have hm_eq : M * 5 ^ (e5 - 2) * p3 ^ (e3' - 1) = 9 * 5 ^ e5 * p3 ^ e3' := by
    have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5]
    have hpp : p3 * p3 ^ (e3' - 1) = p3 ^ e3' := by
      rw [← pow_succ', Nat.sub_add_cancel he3']
    rw [hM]
    calc 9 * 5 ^ 2 * p3 * 5 ^ (e5 - 2) * p3 ^ (e3' - 1)
        = 9 * (5 ^ 2 * 5 ^ (e5 - 2)) * (p3 * p3 ^ (e3' - 1)) := by ring
      _ = 9 * 5 ^ e5 * p3 ^ e3' := by rw [hp5, hpp]
  rw [hm_eq] at h2
  refine ⟨p3 ^ (e3' - 1) * (5 ^ (e5 - 2) * U), h2, ?_⟩
  have hmul := Nat.mul_le_mul_left (p3 ^ (e3' - 1) * 5 ^ (e5 - 2)) hrat
  have hlhs : p3 ^ (e3' - 1) * 5 ^ (e5 - 2) * (80 * M) = 80 * (9 * 5 ^ e5 * p3 ^ e3') := by
    rw [← hm_eq]; ring
  have hrhs : p3 ^ (e3' - 1) * 5 ^ (e5 - 2) * (100 * U) =
      100 * (p3 ^ (e3' - 1) * (5 ^ (e5 - 2) * U)) := by ring
  omega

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


def P3_LIST : List ℕ := [11, 13, 17, 19, 23, 29, 31]
def P3_NO13 : List ℕ := [11, 17, 19, 23, 29, 31]
def P3_GE17 : List ℕ := [17, 19, 23, 29, 31]
def E5_ALL : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
def E5_EVEN : List ℕ := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]
def MOD210_COP : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
   107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191,
   193, 197, 199, 209]
def MOD210_E1 : List ℕ :=
  [1, 13, 31, 37, 43, 61, 67, 73, 97, 103, 121, 127, 151, 157, 163, 181, 187, 193]


def p3Max (e5 : ℕ) : ℕ :=
  if Nat.beq e5 2 then 29 else 31

lemma covBad_w3 {p3 e5 e3' : ℕ} (hp3_mem : p3 ∈ P3_LIST) (he5 : 2 ≤ e5) (he3' : 1 ≤ e3') :
    ∃ U3, CovBad (badOfP3 p3) (9 * 5 ^ e5 * p3 ^ e3') U3 ∧
      80 * (9 * 5 ^ e5 * p3 ^ e3') ≤ 100 * U3 := by
  simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
  rcases hp3_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_2475)
      bad_le_badA ok_mod_2475_5 ok_mod_2475_11 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_2925)
      bad_le_badA ok_mod_2925_5 ok_mod_2925_13 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_3825)
      bad_le_badA ok_mod_3825_5 ok_mod_3825_17 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_4275)
      bad_le_badA ok_mod_4275_5 ok_mod_4275_19 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_5175)
      bad_le_badA ok_mod_5175_5 ok_mod_5175_23 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_6525)
      bad_le_bad29 ok_mod_6525_5 ok_mod_6525_29 (by decide) (by decide) (by decide) he5 he3'
  · exact covBad_base_225_mul (by decide) (by decide) (by decide) (covBad_of_check ok_cov_6975)
      bad_le_bad31 ok_mod_6975_5 ok_mod_6975_31 (by decide) (by decide) (by decide) he5 he3'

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

lemma mod210_e1_mem {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 = 1) (h50 : r % 5 ≠ 0) (h54 : r % 5 ≠ 4) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_E1 := by
  have hchk : (List.range 210).all (fun k =>
      if k % 2 != 0 && k % 3 == 1 && k % 5 != 0 && k % 5 != 4 && k % 7 != 0 then k ∈ MOD210_E1 else true) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  have h2' : r % 2 = 1 := by omega
  have hc : (r % 2 != 0 && r % 3 == 1 && r % 5 != 0 && r % 5 != 4 && r % 7 != 0) = true := by
    simp [h2', h3, h50, h54, h7]
  rw [hc] at h
  simpa using h

lemma mod210_cop_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : p % 210 ∈ MOD210_COP := by
  have hns := prime_not_dvd_small hp h7
  exact mod210_cop_mem (Nat.mod_lt p (by decide))
    (by have := hns.1; omega) (by have := hns.2.1; omega)
    (by have := hns.2.2.1; omega) (by have := hns.2.2.2; omega)


/- ## Section 3: Kernel verification of `36 ≤ D3`, `12 ≤ D4`, `6 ≤ D5` (for `w5 < LIM5`), odd squares, and `E = 36` -/

/- ### 3.1: `36 ≤ D3` and `12 ≤ D4` (`ok_w6h2_d3_d4`) -/

def checkD4Pow (w3 s3 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (q + 2) * (q + 4)) then true
    else if Nat.ble (2 * w3 * pe4) (s3 * s4p) then true
    else
      Nat.ble 12 (2 * w3 * pe4 - s3 * s4p) && checkD4Pow w3 s3 q fuel (pe4 * q) (s4p * q + 1)

def checkW3D3D4 (w3 s3 p3 : ℕ) : Bool :=
  if Nat.ble (2 * w3) s3 then true
  else
    let d3 := 2 * w3 - s3
    let ok3 := Nat.ble 36 d3
    let q := s3 / d3 + 1
    let ok4 :=
      if Nat.ble q p3 || Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 ||
         Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
         Nat.ble LIMIT (w3 * q * (q + 2) * (q + 4)) then true
      else checkD4Pow w3 s3 q 10 q (q + 1)
    ok3 && ok4

def checkP3D3D4 (w2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) then true
    else checkW3D3D4 (w2 * pe3) (s2 * s3p) p3 &&
         checkP3D3D4 w2 s2 p3 fuel (pe3 * p3) (s3p * p3 + 1)

def checkD3D4All : Bool :=
  E5_ALL.all fun e5 =>
    let w2 := 9 * 5 ^ e5
    if Nat.ble LIMIT (w2 * 11 * 13 * 17 * 19) then true
    else
      let s2 := 13 * powSum 5 e5
      let pm := p3Max e5
      P3_LIST.all fun p3 =>
        if Nat.blt pm p3 then true
        else checkP3D3D4 w2 s2 p3 20 p3 (p3 + 1)

theorem ok_w6h2_d3_d4 : checkD3D4All = true := by decide +kernel

lemma checkD4Pow_sound : ∀ (fuel : ℕ) {w3 s3 q k : ℕ},
    1 ≤ q → checkD4Pow w3 s3 q fuel (q ^ k) (powSum q k) = true →
    ∀ e, k ≤ e → w3 * q ^ e * (q + 2) * (q + 4) < LIMIT →
    s3 * powSum q e < 2 * (w3 * q ^ e) →
    12 ≤ 2 * (w3 * q ^ e) - s3 * powSum q e
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkD4Pow] at h
  | fuel + 1, w3, s3, q, k, hq1, h, e, hke, hlim, hdef => by
    simp only [checkD4Pow] at h
    by_cases hlim_k : LIMIT ≤ w3 * q ^ k * (q + 2) * (q + 4)
    · have hmono : w3 * q ^ k * (q + 2) * (q + 4) ≤ w3 * q ^ e * (q + 2) * (q + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hke)))
      omega
    · rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hab_k : 2 * w3 * q ^ k ≤ s3 * powSum q k
      · obtain ⟨d, rfl⟩ : ∃ d, e = k + d := ⟨e - k, by omega⟩
        have hbad := powSum_ge_ratio_step (w := w3) (sw := s3) (p := q) (e := k) (by linarith) d
        omega
      · rw [ble_false (by omega)] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
        by_cases heq : e = k
        · subst heq; rw [mul_assoc] at h; exact h.1
        · have hnext : checkD4Pow w3 s3 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
            rw [pow_succ, powSum]; exact h.2
          exact checkD4Pow_sound fuel hq1 hnext e (by omega) hlim hdef

lemma checkW3D3D4_sound {w3 s3 p3 : ℕ} (hchk : checkW3D3D4 w3 s3 p3 = true) (hdef3 : s3 < 2 * w3) :
    36 ≤ 2 * w3 - s3 ∧
    (∀ p4 e4, p4.Prime → p3 < p4 → 7 < p4 → 1 ≤ e4 →
      w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT →
      s3 * powSum p4 e4 < 2 * (w3 * p4 ^ e4) →
      (2 * w3 - s3) * (p4 - 1) < 3 * s3 →
      12 ≤ 2 * (w3 * p4 ^ e4) - s3 * powSum p4 e4) := by
  simp only [checkW3D3D4] at hchk
  rw [ble_false (by omega)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hd3_36, hok4⟩ := hchk
  set d3 := 2 * w3 - s3
  refine ⟨hd3_36, ?_⟩
  intro p4 e4 hp4 hp34 hp4_7 he4 hlim4 hdef4 htail3
  by_cases hge : 2 * w3 ≤ d3 * p4
  · have h12p : 12 * (p4 - 1) < s3 := by
      have := Nat.mul_le_mul_right (p4 - 1) hd3_36
      omega
    exact next_def_ge_of_d_mul_ge hp4.one_lt hdef3 hdef4 hge h12p
  · have hlow : s3 < d3 * p4 := deficient_lower_p hp4.pos he4 hdef3 hdef4
    have hp4_eq : p4 = s3 / d3 + 1 := div_add_one_eq_of_bounds (by omega) hlow (by omega)
    have hns := prime_not_dvd_small hp4 hp4_7
    have hlim4_1 : w3 * p4 * (p4 + 2) * (p4 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left w3 (Nat.le_self_pow (by omega) p4)))) hlim4
    rw [← hp4_eq] at hok4
    have hf : (Nat.ble p4 p3 || Nat.beq (p4 % 2) 0 || Nat.beq (p4 % 3) 0 ||
        Nat.beq (p4 % 5) 0 || Nat.beq (p4 % 7) 0 ||
        Nat.ble LIMIT (w3 * p4 * (p4 + 2) * (p4 + 4))) = false := by
      simp [ble_false (by omega : p3 < p4), beq_false hns.1, beq_false hns.2.1,
        beq_false hns.2.2.1, beq_false hns.2.2.2, ble_false hlim4_1]
    rw [hf] at hok4; simp only [Bool.false_eq_true, ↓reduceIte] at hok4
    have hstart : checkD4Pow w3 s3 p4 10 (p4 ^ 1) (powSum p4 1) = true := by simpa [powSum] using hok4
    exact checkD4Pow_sound 10 hp4.pos hstart e4 he4 hlim4 hdef4

lemma checkP3D3D4_sound : ∀ (fuel : ℕ) {w2 s2 p3 k : ℕ},
    1 ≤ p3 → checkP3D3D4 w2 s2 p3 fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3', k ≤ e3' → w2 * p3 ^ e3' * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT →
    checkW3D3D4 (w2 * p3 ^ e3') (s2 * powSum p3 e3') p3 = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [checkP3D3D4] at h
  | fuel + 1, w2, s2, p3, k, hp3, h, e3', hke, hlim => by
    simp only [checkP3D3D4] at h
    have hlim_k : w2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 hke))))) hlim
    rw [ble_false hlim_k] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3' = k
    · subst heq; exact h.1
    · have hnext : checkP3D3D4 w2 s2 p3 fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP3D3D4_sound fuel hp3 hnext e3' (by omega) hlim

lemma w6h2_d3_d4 {e5 p3 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (he5_mem : e5 ∈ E5_ALL) (hp3_mem : p3 ∈ P3_LIST)
    (hp3_le : p3 ≤ p3Max e5)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hlim : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIMIT)
    (hdef3 : 13 * powSum 5 e5 * powSum p3 e3' < 2 * (9 * 5 ^ e5 * p3 ^ e3'))
    (hdef4 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4))
    (hab : 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) <
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6) :
    36 ≤ 2 * (9 * 5 ^ e5 * p3 ^ e3') - 13 * powSum 5 e5 * powSum p3 e3' ∧
    12 ≤ 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4) -
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 := by
  have hp3_11 : 11 ≤ p3 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h34 : p3 + 2 ≤ p4 := by omega
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hlim4 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans h45 (Nat.le_self_pow (by omega) p5)))
      (le_trans (by omega) (Nat.le_self_pow (by omega) p6))) hlim
  have hlim3 : 9 * 5 ^ e5 * p3 ^ e3' * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans h34 (Nat.le_self_pow (by omega) p4))) (by omega)) (by omega)) hlim4
  have hlim2 : 9 * 5 ^ e5 * 11 * 13 * 17 * 19 < LIMIT := by
    have hq13 : 13 ≤ p4 := by omega
    have hr17 : 17 ≤ p5 := by
      by_contra hlt; have : p5 = 15 := by omega
      subst this; exact absurd hp5 (by decide)
    have hs19 : 19 ≤ p6 := by omega
    have h1 : 9 * 5 ^ e5 * 11 * 13 * 17 * 19 ≤ 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans hp3_11 (Nat.le_self_pow (by omega) p3)))
        (le_trans hq13 (Nat.le_self_pow (by omega) p4)))
        (le_trans hr17 (Nat.le_self_pow (by omega) p5)))
        (le_trans hs19 (Nat.le_self_pow (by omega) p6))
    omega
  have hall := ok_w6h2_d3_d4
  simp only [checkD3D4All, List.all_eq_true] at hall
  have h1 := hall e5 he5_mem
  rw [ble_false hlim2] at h1; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 p3 hp3_mem
  rw [blt_false hp3_le] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hstart : checkP3D3D4 (9 * 5 ^ e5) (13 * powSum 5 e5) p3 20 (p3 ^ 1) (powSum p3 1) = true := by
    simpa [powSum] using h2
  have hw3 := checkP3D3D4_sound 20 hp3.pos hstart e3' he3' hlim3
  obtain ⟨hd3, hd4_fn⟩ := checkW3D3D4_sound hw3 hdef3
  have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
    (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab
  have htail3 := d_bound_tail3 hdef3 (by omega) hab3
  exact ⟨hd3, hd4_fn p4 e4 hp4 hp34 (by omega) he4 hlim4 hdef4 htail3⟩

/- ### 3.2: `6 ≤ D5` for `w5 < LIM5` (`ok_w6h2_d5_small`) -/

def checkD5Pow (w4 s4 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIM5 (w4 * pe5) then true
    else if Nat.ble (2 * w4 * pe5) (s4 * s5p) then true
    else Nat.ble 6 (2 * w4 * pe5 - s4 * s5p) && checkD5Pow w4 s4 q fuel (pe5 * q) (s5p * q + 1)

def checkW4D5 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let q := s4 / d4 + 1
    if Nat.ble q p4 || Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 ||
       Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 || Nat.ble LIM5 (w4 * q) then true
    else checkD5Pow w4 s4 q 10 q (q + 1)

def checkD5P4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIM5 (w3 * pe4 * (p4 + 2)) then true
    else if Nat.ble (2 * w3 * pe4) (s3 * s4p) then true
    else checkW4D5 (w3 * pe4) (s3 * s4p) p4 && checkD5P4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkD5P4Loop (w3 s3 lo4 ub4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIM5 (w3 * base * (base + 2)) || Nat.blt ub4 base then true
    else
      (MOD210_COP.all fun r =>
        let p4 := base + r
        if Nat.blt p4 lo4 || Nat.blt ub4 p4 || Nat.ble LIM5 (w3 * p4 * (p4 + 2)) then true
        else checkD5P4Pow w3 s3 p4 10 p4 (p4 + 1)) &&
      checkD5P4Loop w3 s3 lo4 ub4 fuel (base + 210)

def checkD5W3 (w3 s3 p3 : ℕ) : Bool :=
  if Nat.ble (2 * w3) s3 then true
  else
    let d3 := 2 * w3 - s3
    let lo4 := max (p3 + 2) (s3 / d3 + 1)
    let ub4 := 3 * s3 / d3 + 1
    checkD5P4Loop w3 s3 lo4 ub4 10 ((lo4 / 210) * 210)

def checkD5P3Pow (w2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIM5 (w2 * pe3 * (p3 + 2) * (p3 + 4)) then true
    else checkD5W3 (w2 * pe3) (s2 * s3p) p3 &&
         checkD5P3Pow w2 s2 p3 fuel (pe3 * p3) (s3p * p3 + 1)

def checkD5SmallAll : Bool :=
  E5_ALL.all fun e5 =>
    let w2 := 9 * 5 ^ e5
    if Nat.ble LIM5 (w2 * 11 * 13 * 17) then true
    else
      let s2 := 13 * powSum 5 e5
      let pm := p3Max e5
      P3_LIST.all fun p3 =>
        if Nat.blt pm p3 then true
        else checkD5P3Pow w2 s2 p3 10 p3 (p3 + 1)

theorem ok_w6h2_d5_small : checkD5SmallAll = true := by decide +kernel

lemma checkD5Pow_sound : ∀ (fuel : ℕ) {w4 s4 q k : ℕ},
    1 ≤ q → checkD5Pow w4 s4 q fuel (q ^ k) (powSum q k) = true →
    ∀ e, k ≤ e → w4 * q ^ e < LIM5 → s4 * powSum q e < 2 * (w4 * q ^ e) →
    6 ≤ 2 * (w4 * q ^ e) - s4 * powSum q e
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkD5Pow] at h
  | fuel + 1, w4, s4, q, k, hq1, h, e, hke, hlim, hdef => by
    simp only [checkD5Pow] at h
    by_cases hlim_k : LIM5 ≤ w4 * q ^ k
    · have : w4 * q ^ k ≤ w4 * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hke)
      omega
    · rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hab_k : 2 * w4 * q ^ k ≤ s4 * powSum q k
      · obtain ⟨d, rfl⟩ : ∃ d, e = k + d := ⟨e - k, by omega⟩
        have hbad := powSum_ge_ratio_step (w := w4) (sw := s4) (p := q) (e := k) (by linarith) d
        omega
      · rw [ble_false (by omega)] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
        by_cases heq : e = k
        · subst heq; rw [mul_assoc] at h; exact h.1
        · have hnext : checkD5Pow w4 s4 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
            rw [pow_succ, powSum]; exact h.2
          exact checkD5Pow_sound fuel hq1 hnext e (by omega) hlim hdef

lemma checkW4D5_sound {w4 s4 p4 : ℕ} (hchk : checkW4D5 w4 s4 p4 = true)
    (hdef4 : s4 < 2 * w4) (hd4_12 : 12 ≤ 2 * w4 - s4) :
    ∀ p5 e5', p5.Prime → p4 < p5 → 7 < p5 → 1 ≤ e5' →
      w4 * p5 ^ e5' < LIM5 → s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5') →
      (2 * w4 - s4) * (p5 - 1) < 2 * s4 →
      6 ≤ 2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5' := by
  simp only [checkW4D5] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d4 := 2 * w4 - s4
  intro p5 e5' hp5 hp45 hp5_7 he5' hlim5 hdef5 htail2
  by_cases hge : 2 * w4 ≤ d4 * p5
  · have h6p : 6 * (p5 - 1) < s4 := by
      have := Nat.mul_le_mul_right (p5 - 1) hd4_12
      omega
    exact next_def_ge_of_d_mul_ge hp5.one_lt hdef4 hdef5 hge h6p
  · have hlow : s4 < d4 * p5 := deficient_lower_p hp5.pos he5' hdef4 hdef5
    have hp5_eq : p5 = s4 / d4 + 1 := div_add_one_eq_of_bounds (by omega) hlow (by omega)
    have hns := prime_not_dvd_small hp5 hp5_7
    have hlim5_1 : w4 * p5 < LIM5 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w4 (Nat.le_self_pow (by omega) p5)) hlim5
    rw [← hp5_eq] at hchk
    have hf : (Nat.ble p5 p4 || Nat.beq (p5 % 2) 0 || Nat.beq (p5 % 3) 0 ||
        Nat.beq (p5 % 5) 0 || Nat.beq (p5 % 7) 0 || Nat.ble LIM5 (w4 * p5)) = false := by
      simp [ble_false (by omega : p4 < p5), beq_false hns.1, beq_false hns.2.1,
        beq_false hns.2.2.1, beq_false hns.2.2.2, ble_false hlim5_1]
    rw [hf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hstart : checkD5Pow w4 s4 p5 10 (p5 ^ 1) (powSum p5 1) = true := by simpa [powSum] using hchk
    exact checkD5Pow_sound 10 hp5.pos hstart e5' he5' hlim5 hdef5

lemma checkD5P4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkD5P4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) < LIM5 → s3 * powSum p4 e4 < 2 * (w3 * p4 ^ e4) →
    checkW4D5 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkD5P4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hdef => by
    simp only [checkD5P4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) < LIM5 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * w3 * p4 ^ k ≤ s3 * powSum p4 k
    · obtain ⟨d, rfl⟩ : ∃ d, e4 = k + d := ⟨e4 - k, by omega⟩
      have hbad := powSum_ge_ratio_step (w := w3) (sw := s3) (p := p4) (e := k) (by linarith) d
      omega
    · rw [ble_false (by omega)] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e4 = k
      · subst heq; exact h.1
      · have hnext : checkD5P4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkD5P4Pow_sound fuel hp4 hnext e4 (by omega) hlim hdef

lemma checkD5P4Loop_sound : ∀ (fuel : ℕ) {w3 s3 lo4 ub4 base : ℕ},
    base % 210 = 0 → checkD5P4Loop w3 s3 lo4 ub4 fuel base = true →
    ∀ p4, base ≤ p4 → lo4 ≤ p4 → p4 ≤ ub4 → p4 % 210 ∈ MOD210_COP →
    w3 * p4 * (p4 + 2) < LIM5 →
    checkD5P4Pow w3 s3 p4 10 (p4 ^ 1) (powSum p4 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [checkD5P4Loop] at h
  | fuel + 1, w3, s3, lo4, ub4, base, hdiv, h, p4, hbp, hlo, hub, hmem, hlim => by
    simp only [checkD5P4Loop] at h
    have hlim_b : w3 * base * (base + 2) < LIM5 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w3 hbp) (by omega)) hlim
    have h1 : (Nat.ble LIM5 (w3 * base * (base + 2)) || Nat.blt ub4 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub4)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p4 < base + 210
    · have hp4_eq : base + p4 % 210 = p4 := by omega
      have hr := h.1 (p4 % 210) hmem
      rw [hp4_eq] at hr
      have h2 : (Nat.blt p4 lo4 || Nat.blt ub4 p4 || Nat.ble LIM5 (w3 * p4 * (p4 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      simpa [powSum] using hr
    · exact checkD5P4Loop_sound fuel (by omega) h.2 p4 (by omega) hlo hub hmem hlim

lemma checkD5P3Pow_sound : ∀ (fuel : ℕ) {w2 s2 p3 k : ℕ},
    1 ≤ p3 → checkD5P3Pow w2 s2 p3 fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3', k ≤ e3' → w2 * p3 ^ e3' * (p3 + 2) * (p3 + 4) < LIM5 →
    checkD5W3 (w2 * p3 ^ e3') (s2 * powSum p3 e3') p3 = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [checkD5P3Pow] at h
  | fuel + 1, w2, s2, p3, k, hp3, h, e3', hke, hlim => by
    simp only [checkD5P3Pow] at h
    have hlim_k : w2 * p3 ^ k * (p3 + 2) * (p3 + 4) < LIM5 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3' = k
    · subst heq; exact h.1
    · have hnext : checkD5P3Pow w2 s2 p3 fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkD5P3Pow_sound fuel hp3 hnext e3' (by omega) hlim

lemma w6h2_d5_small {e5 p3 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (he5_mem : e5 ∈ E5_ALL) (hp3_mem : p3 ∈ P3_LIST)
    (hp3_le : p3 ≤ p3Max e5)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (_he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hlim5 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' < LIM5)
    (hdef3 : 13 * powSum 5 e5 * powSum p3 e3' < 2 * (9 * 5 ^ e5 * p3 ^ e3'))
    (hdef4 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4))
    (hdef5 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5'))
    (hd4_12 : 12 ≤ 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4) -
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4)
    (hab : 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) <
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6) :
    6 ≤ 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5') -
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' := by
  have hp3_11 : 11 ≤ p3 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h34 : p3 + 2 ≤ p4 := by omega
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hlim4 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) < LIM5 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans h45 (Nat.le_self_pow (by omega) p5))) hlim5
  have hlim4_1 : 9 * 5 ^ e5 * p3 ^ e3' * p4 * (p4 + 2) < LIM5 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p4))) hlim4
  have hlim3 : 9 * 5 ^ e5 * p3 ^ e3' * (p3 + 2) * (p3 + 4) < LIM5 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ h34) (by omega)) hlim4_1
  have hlim2 : 9 * 5 ^ e5 * 11 * 13 * 17 < LIM5 := by
    have hq13 : 13 ≤ p4 := by omega
    have hr17 : 17 ≤ p5 := by
      by_contra hlt; have : p5 = 15 := by omega
      subst this; exact absurd hp5 (by decide)
    have h1 : 9 * 5 ^ e5 * 11 * 13 * 17 ≤ 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans hp3_11 (Nat.le_self_pow (by omega) p3)))
        (le_trans hq13 (Nat.le_self_pow (by omega) p4)))
        (le_trans hr17 (Nat.le_self_pow (by omega) p5))
    omega
  have hall := ok_w6h2_d5_small
  simp only [checkD5SmallAll, List.all_eq_true] at hall
  have h1 := hall e5 he5_mem
  rw [ble_false hlim2] at h1; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 p3 hp3_mem
  rw [blt_false hp3_le] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hstart : checkD5P3Pow (9 * 5 ^ e5) (13 * powSum 5 e5) p3 10 (p3 ^ 1) (powSum p3 1) = true := by
    simpa [powSum] using h2
  have hw3 := checkD5P3Pow_sound 10 hp3.pos hstart e3' he3' hlim3
  simp only [checkD5W3] at hw3
  rw [ble_false (by omega)] at hw3; simp only [Bool.false_eq_true, ↓reduceIte] at hw3
  set w3 := 9 * 5 ^ e5 * p3 ^ e3'
  set s3 := 13 * powSum 5 e5 * powSum p3 e3'
  set d3 := 2 * w3 - s3
  have hd3_pos : 0 < d3 := by omega
  have hp4_low : s3 / d3 + 1 ≤ p4 := div_add_one_le_of_lt hd3_pos (deficient_lower_p hp4.pos he4 hdef3 hdef4)
  have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
    (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab
  have htail3 := d_bound_tail3 hdef3 (by omega) hab3
  have hp4_ub : p4 ≤ 3 * s3 / d3 + 1 := le_div_add_one_of_mul_lt hd3_pos htail3
  have hmem4 : p4 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp4 (by omega)
  have hlo4 : max (p3 + 2) (s3 / d3 + 1) ≤ p4 := max_le h34 hp4_low
  have hbase_le : max (p3 + 2) (s3 / d3 + 1) / 210 * 210 ≤ p4 :=
    le_trans (Nat.div_mul_le_self _ 210) hlo4
  have hp4pow := checkD5P4Loop_sound 10 (by omega) hw3 p4 hbase_le hlo4 hp4_ub hmem4 hlim4_1
  have hw4 := checkD5P4Pow_sound 10 hp4.pos hp4pow e4 he4 hlim4 hdef4
  have hab2 := ab_tail2 hp5.one_lt hp6.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2) le_rfl h56 hab
  have htail2 := d_bound_tail2 hdef4 (by omega) hab2
  exact checkW4D5_sound hw4 hdef4 hd4_12 p5 e5' hp5 hp45 (by omega) he5' hlim5 hdef5 htail2

/- ### 3.3: Odd squares (`E ∉ {7, 11, 67}`, `ok_w6h2_sq`) -/

def checkSqE6Pow (w5 s5 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6) then true
    else if Nat.blt (2 * w5 * pe6) (s5 * s6p) then
      let ex := s5 * s6p - 2 * w5 * pe6
      !Nat.beq ex 7 && !Nat.beq ex 11 && !Nat.beq ex 67
    else
      checkSqE6Pow w5 s5 q fuel (pe6 * (q * q)) (s6p * (q * q) + q + 1)

def checkSqW5 (w5 s5 p5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    if Nat.beq ((2 * w5) % d5) 0 then true
    else
      let q := (2 * w5) / d5
      if Nat.ble q p5 || Nat.ble LIMIT (w5 * q * q) then true
      else checkSqE6Pow w5 s5 q 8 (q * q) (q * q + q + 1)

def checkSqP5Pow (w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (p5 + 2) * (p5 + 2)) then true
    else
      (if Nat.beq (s5p % 3) 0 || Nat.beq (s5p % 5) 0 then true
       else checkSqW5 (w4 * pe5) (s4 * s5p) p5) &&
      checkSqP5Pow w4 s4 p5 fuel (pe5 * (p5 * p5)) (s5p * (p5 * p5) + p5 + 1)

def checkSqP5Loop (w4 s4 lo5 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w4 * base * base * (base + 2) * (base + 2)) || Nat.blt ub5 base then true
    else
      (MOD210_COP.all fun r =>
        let p5 := base + r
        if Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
           Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
           Nat.ble LIMIT (w4 * p5 * p5 * (p5 + 2) * (p5 + 2)) then true
        else checkSqP5Pow w4 s4 p5 8 (p5 * p5) (p5 * p5 + p5 + 1)) &&
      checkSqP5Loop w4 s4 lo5 ub5 fuel (base + 210)

def checkSqW4 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let lo5 := max (p4 + 2) (s4 / d4 + 1)
    let ub5 := 2 * s4 / d4 + 1
    checkSqP5Loop w4 s4 lo5 ub5 10 ((lo5 / 210) * 210)

def checkSqP4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4)) then true
    else
      (if Nat.beq (s4p % 3) 0 || Nat.beq (s4p % 5) 0 then true
       else checkSqW4 (w3 * pe4) (s3 * s4p) p4) &&
      checkSqP4Pow w3 s3 p4 fuel (pe4 * (p4 * p4)) (s4p * (p4 * p4) + p4 + 1)

def checkSqP4Loop (w3 s3 lo4 ub4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w3 * base * base * (base + 2) * (base + 2) * (base + 4) * (base + 4)) ||
       Nat.blt ub4 base then true
    else
      (MOD210_COP.all fun r =>
        let p4 := base + r
        if Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
           Nat.beq (p4 % 11) 0 || Nat.beq (p4 % 13) 0 ||
           Nat.ble LIMIT (w3 * p4 * p4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4)) then true
        else checkSqP4Pow w3 s3 p4 8 (p4 * p4) (p4 * p4 + p4 + 1)) &&
      checkSqP4Loop w3 s3 lo4 ub4 fuel (base + 210)

def checkSqW3 (w3 s3 p3 : ℕ) : Bool :=
  if Nat.ble (2 * w3) s3 then true
  else
    let d3 := 2 * w3 - s3
    let lo4 := max (p3 + 2) (s3 / d3 + 1)
    let ub4 := 3 * s3 / d3 + 1
    checkSqP4Loop w3 s3 lo4 ub4 8 ((lo4 / 210) * 210)

def checkSqP3Pow (w2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * (p3 + 2) * (p3 + 2) * (p3 + 4) * (p3 + 4) * (p3 + 6) * (p3 + 6)) then true
    else
      (if Nat.beq (s3p % 3) 0 || Nat.beq (s3p % 5) 0 then true
       else checkSqW3 (w2 * pe3) (s2 * s3p) p3) &&
      checkSqP3Pow w2 s2 p3 fuel (pe3 * (p3 * p3)) (s3p * (p3 * p3) + p3 + 1)

def checkSqAll : Bool :=
  E5_EVEN.all fun e5 =>
    let w2 := 9 * 5 ^ e5
    if Nat.ble LIMIT (w2 * 11 * 11 * 17 * 17 * 19 * 19 * 23 * 23) then true
    else
      let s2 := 13 * powSum 5 e5
      let pm := p3Max e5
      P3_NO13.all fun p3 =>
        if Nat.blt pm p3 || (Nat.ble 17 p3 && Nat.beq (s2 % p3) 0) then true
        else checkSqP3Pow w2 s2 p3 10 (p3 * p3) (p3 * p3 + p3 + 1)

theorem ok_w6h2_sq : checkSqAll = true := by decide +kernel

lemma checkSqE6Pow_sound : ∀ (fuel : ℕ) {w5 s5 q k : ℕ},
    1 ≤ q → checkSqE6Pow w5 s5 q fuel (q ^ (2 * k)) (powSum q (2 * k)) = true →
    ∀ m, k ≤ m → w5 * q ^ (2 * m) < LIMIT →
    2 * (w5 * q ^ (2 * m)) < s5 * powSum q (2 * m) →
    (∀ j, j < 2 * m → s5 * powSum q j < 2 * (w5 * q ^ j)) →
    s5 * powSum q (2 * m) - 2 * (w5 * q ^ (2 * m)) ≠ 7 ∧
    s5 * powSum q (2 * m) - 2 * (w5 * q ^ (2 * m)) ≠ 11 ∧
    s5 * powSum q (2 * m) - 2 * (w5 * q ^ (2 * m)) ≠ 67
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkSqE6Pow] at h
  | fuel + 1, w5, s5, q, k, hq1, h, m, hkm, hlim, hab, hdef_prev => by
    simp only [checkSqE6Pow] at h
    have hlim_k : w5 * q ^ (2 * k) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hq1 (by omega))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : m = k
    · subst heq
      have hblt : Nat.blt (2 * w5 * q ^ (2 * m)) (s5 * powSum q (2 * m)) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w5 * q ^ (2 * m) = 2 * (w5 * q ^ (2 * m)) := by ring
      rw [hmul] at h
      exact ⟨fun he => by rw [he] at h; exact absurd h.1.1 (by decide),
             fun he => by rw [he] at h; exact absurd h.1.2 (by decide),
             fun he => by rw [he] at h; exact absurd h.2 (by decide)⟩
    · have hprev := hdef_prev (2 * k) (by omega)
      have hblt : Nat.blt (2 * w5 * q ^ (2 * k)) (s5 * powSum q (2 * k)) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkSqE6Pow w5 s5 q fuel (q ^ (2 * (k + 1))) (powSum q (2 * (k + 1))) = true := by
        have h1 : q ^ (2 * (k + 1)) = q ^ (2 * k) * (q * q) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
        have h2 : powSum q (2 * (k + 1)) = powSum q (2 * k) * (q * q) + q + 1 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact powSum_step2 q (2 * k)
        rw [h1, h2]; exact h
      exact checkSqE6Pow_sound fuel hq1 hnext m (by omega) hlim hab hdef_prev

lemma checkSqW5_sound {w5 s5 p5 p6 m : ℕ} (hp6 : p6.Prime) (hp56 : p5 < p6) (hm : 1 ≤ m)
    (hdef5 : s5 < 2 * w5) (hlim : w5 * p6 ^ (2 * m) < LIMIT)
    (hab : 2 * (w5 * p6 ^ (2 * m)) < s5 * powSum p6 (2 * m))
    (hdef_prev : ∀ j, j < 2 * m → s5 * powSum p6 j < 2 * (w5 * p6 ^ j))
    (hchk : checkSqW5 w5 s5 p5 = true) :
    s5 * powSum p6 (2 * m) - 2 * (w5 * p6 ^ (2 * m)) ≠ 7 ∧
    s5 * powSum p6 (2 * m) - 2 * (w5 * p6 ^ (2 * m)) ≠ 11 ∧
    s5 * powSum p6 (2 * m) - 2 * (w5 * p6 ^ (2 * m)) ≠ 67 := by
  simp only [checkSqW5] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  have huq : d5 * p6 < 2 * w5 ∧ 2 * w5 < d5 * (p6 + 1) :=
    unique_q_bounds hp6 (by omega) hdef5 hab (hdef_prev (2 * m - 1) (by omega))
  obtain ⟨hmod_ne, hp6_eq⟩ := unique_q_eq hd5_pos huq.1 huq.2
  have hbeq : Nat.beq ((2 * w5) % d5) 0 = false := beq_false hmod_ne
  rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [← hp6_eq] at hchk
  have hlim2 : w5 * p6 * p6 < LIMIT := by
    have h1 : p6 * p6 ≤ p6 ^ (2 * m) := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hp6.pos (by omega)
    have h2 : w5 * (p6 * p6) ≤ w5 * p6 ^ (2 * m) := Nat.mul_le_mul_left w5 h1
    linarith only [h2, hlim, show w5 * p6 * p6 = w5 * (p6 * p6) by ring]
  have hf : (Nat.ble p6 p5 || Nat.ble LIMIT (w5 * p6 * p6)) = false := by
    simp [ble_false hp56, ble_false hlim2]
  rw [hf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkSqE6Pow w5 s5 p6 8 (p6 ^ (2 * 1)) (powSum p6 (2 * 1)) = true := by
    have h1 : p6 ^ (2 * 1) = p6 * p6 := by ring
    have h2 : powSum p6 (2 * 1) = p6 * p6 + p6 + 1 := by simp [powSum]; ring
    rw [h1, h2]; exact hchk
  exact checkSqE6Pow_sound 8 hp6.pos hstart m hm hlim hab hdef_prev

lemma checkSqP5Pow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkSqP5Pow w4 s4 p5 fuel (p5 ^ (2 * k)) (powSum p5 (2 * k)) = true →
    ∀ m, k ≤ m → w4 * p5 ^ (2 * m) * (p5 + 2) * (p5 + 2) < LIMIT →
    powSum p5 (2 * m) % 3 ≠ 0 → powSum p5 (2 * m) % 5 ≠ 0 →
    checkSqW5 (w4 * p5 ^ (2 * m)) (s4 * powSum p5 (2 * m)) p5 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkSqP5Pow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, m, hkm, hlim, hm3, hm5 => by
    simp only [checkSqP5Pow] at h
    have hlim_k : w4 * p5 ^ (2 * k) * (p5 + 2) * (p5 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 (by omega))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : m = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p5 (2 * m) % 3) 0 || Nat.beq (powSum p5 (2 * m) % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simpa using h1
    · have hnext : checkSqP5Pow w4 s4 p5 fuel (p5 ^ (2 * (k + 1))) (powSum p5 (2 * (k + 1))) = true := by
        have h1 : p5 ^ (2 * (k + 1)) = p5 ^ (2 * k) * (p5 * p5) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
        have h2 : powSum p5 (2 * (k + 1)) = powSum p5 (2 * k) * (p5 * p5) + p5 + 1 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact powSum_step2 p5 (2 * k)
        rw [h1, h2]; exact h.2
      exact checkSqP5Pow_sound fuel hp5 hnext m (by omega) hlim hm3 hm5

lemma checkSqP5Loop_sound : ∀ (fuel : ℕ) {w4 s4 lo5 ub5 base : ℕ},
    base % 210 = 0 → checkSqP5Loop w4 s4 lo5 ub5 fuel base = true →
    ∀ p5, base ≤ p5 → lo5 ≤ p5 → p5 ≤ ub5 → p5 % 210 ∈ MOD210_COP →
    p5 % 11 ≠ 0 → p5 % 13 ≠ 0 →
    w4 * p5 * p5 * (p5 + 2) * (p5 + 2) < LIMIT →
    checkSqP5Pow w4 s4 p5 8 (p5 ^ (2 * 1)) (powSum p5 (2 * 1)) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [checkSqP5Loop] at h
  | fuel + 1, w4, s4, lo5, ub5, base, hdiv, h, p5, hbp, hlo, hub, hmem, h11, h13, hlim => by
    simp only [checkSqP5Loop] at h
    have hlim_b : w4 * base * base * (base + 2) * (base + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hbp) hbp)
        (by omega)) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w4 * base * base * (base + 2) * (base + 2)) || Nat.blt ub5 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub5)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p5 < base + 210
    · have hp5_eq : base + p5 % 210 = p5 := by omega
      have hr := h.1 (p5 % 210) hmem
      rw [hp5_eq] at hr
      have h2 : (Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
          Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
          Nat.ble LIMIT (w4 * p5 * p5 * (p5 + 2) * (p5 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have ha : p5 ^ (2 * 1) = p5 * p5 := by ring
      have hb : powSum p5 (2 * 1) = p5 * p5 + p5 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact hr
    · exact checkSqP5Loop_sound fuel (by omega) h.2 p5 (by omega) hlo hub hmem h11 h13 hlim

lemma checkSqP4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkSqP4Pow w3 s3 p4 fuel (p4 ^ (2 * k)) (powSum p4 (2 * k)) = true →
    ∀ m, k ≤ m → w3 * p4 ^ (2 * m) * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) < LIMIT →
    powSum p4 (2 * m) % 3 ≠ 0 → powSum p4 (2 * m) % 5 ≠ 0 →
    checkSqW4 (w3 * p4 ^ (2 * m)) (s3 * powSum p4 (2 * m)) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkSqP4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, m, hkm, hlim, hm3, hm5 => by
    simp only [checkSqP4Pow] at h
    have hlim_k : w3 * p4 ^ (2 * k) * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 (by omega))))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : m = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p4 (2 * m) % 3) 0 || Nat.beq (powSum p4 (2 * m) % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simpa using h1
    · have hnext : checkSqP4Pow w3 s3 p4 fuel (p4 ^ (2 * (k + 1))) (powSum p4 (2 * (k + 1))) = true := by
        have h1 : p4 ^ (2 * (k + 1)) = p4 ^ (2 * k) * (p4 * p4) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
        have h2 : powSum p4 (2 * (k + 1)) = powSum p4 (2 * k) * (p4 * p4) + p4 + 1 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact powSum_step2 p4 (2 * k)
        rw [h1, h2]; exact h.2
      exact checkSqP4Pow_sound fuel hp4 hnext m (by omega) hlim hm3 hm5

lemma checkSqP4Loop_sound : ∀ (fuel : ℕ) {w3 s3 lo4 ub4 base : ℕ},
    base % 210 = 0 → checkSqP4Loop w3 s3 lo4 ub4 fuel base = true →
    ∀ p4, base ≤ p4 → lo4 ≤ p4 → p4 ≤ ub4 → p4 % 210 ∈ MOD210_COP →
    p4 % 11 ≠ 0 → p4 % 13 ≠ 0 →
    w3 * p4 * p4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) < LIMIT →
    checkSqP4Pow w3 s3 p4 8 (p4 ^ (2 * 1)) (powSum p4 (2 * 1)) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [checkSqP4Loop] at h
  | fuel + 1, w3, s3, lo4, ub4, base, hdiv, h, p4, hbp, hlo, hub, hmem, h11, h13, hlim => by
    simp only [checkSqP4Loop] at h
    have hlim_b : w3 * base * base * (base + 2) * (base + 2) * (base + 4) * (base + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left w3 hbp) hbp) (by omega)) (by omega)) (by omega)) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w3 * base * base * (base + 2) * (base + 2) * (base + 4) * (base + 4)) ||
        Nat.blt ub4 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub4)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p4 < base + 210
    · have hp4_eq : base + p4 % 210 = p4 := by omega
      have hr := h.1 (p4 % 210) hmem
      rw [hp4_eq] at hr
      have h2 : (Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
          Nat.beq (p4 % 11) 0 || Nat.beq (p4 % 13) 0 ||
          Nat.ble LIMIT (w3 * p4 * p4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have ha : p4 ^ (2 * 1) = p4 * p4 := by ring
      have hb : powSum p4 (2 * 1) = p4 * p4 + p4 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact hr
    · exact checkSqP4Loop_sound fuel (by omega) h.2 p4 (by omega) hlo hub hmem h11 h13 hlim

lemma checkSqP3Pow_sound : ∀ (fuel : ℕ) {w2 s2 p3 k : ℕ},
    1 ≤ p3 → checkSqP3Pow w2 s2 p3 fuel (p3 ^ (2 * k)) (powSum p3 (2 * k)) = true →
    ∀ m, k ≤ m → w2 * p3 ^ (2 * m) * (p3 + 2) * (p3 + 2) * (p3 + 4) * (p3 + 4) * (p3 + 6) * (p3 + 6) < LIMIT →
    powSum p3 (2 * m) % 3 ≠ 0 → powSum p3 (2 * m) % 5 ≠ 0 →
    checkSqW3 (w2 * p3 ^ (2 * m)) (s2 * powSum p3 (2 * m)) p3 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkSqP3Pow] at h
  | fuel + 1, w2, s2, p3, k, hp3, h, m, hkm, hlim, hm3, hm5 => by
    simp only [checkSqP3Pow] at h
    have hlim_k : w2 * p3 ^ (2 * k) * (p3 + 2) * (p3 + 2) * (p3 + 4) * (p3 + 4) * (p3 + 6) * (p3 + 6) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 (by omega))))))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : m = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p3 (2 * m) % 3) 0 || Nat.beq (powSum p3 (2 * m) % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simpa using h1
    · have hnext : checkSqP3Pow w2 s2 p3 fuel (p3 ^ (2 * (k + 1))) (powSum p3 (2 * (k + 1))) = true := by
        have h1 : p3 ^ (2 * (k + 1)) = p3 ^ (2 * k) * (p3 * p3) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
        have h2 : powSum p3 (2 * (k + 1)) = powSum p3 (2 * k) * (p3 * p3) + p3 + 1 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact powSum_step2 p3 (2 * k)
        rw [h1, h2]; exact h.2
      exact checkSqP3Pow_sound fuel hp3 hnext m (by omega) hlim hm3 hm5

lemma w6h2_sq_not_7_11_67 {e5 p3 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (he5_lo : 2 ≤ e5) (he5_hi : e5 ≤ 22)
    (hp3_mem : p3 ∈ P3_LIST) (hp3_le : p3 ≤ p3Max e5)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hlim : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIMIT)
    (hdef3 : 13 * powSum 5 e5 * powSum p3 e3' < 2 * (9 * 5 ^ e5 * p3 ^ e3'))
    (hdef4 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4))
    (hdef5 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5'))
    (hab : 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) <
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 →
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 j <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ j)) :
    13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 7 ∧
    13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 11 ∧
    13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 67 := by
  set n := 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6
  set sn := 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6
  by_contra hbad
  have hE_or : sn - 2 * n = 7 ∨ sn - 2 * n = 11 ∨ sn - 2 * n = 67 := by tauto
  have hsn_odd : sn % 2 = 1 := by rcases hE_or with h | h | h <;> omega
  have hnot3 : ¬ 3 ∣ sn := by
    intro h3
    have h3n : 3 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _
    have h3E : 3 ∣ (sn - 2 * n) := Nat.dvd_sub h3 (dvd_mul_of_dvd_right h3n 2)
    rcases hE_or with h | h | h <;> rw [h] at h3E <;> norm_num at h3E
  have hnot5 : ¬ 5 ∣ sn := by
    intro h5
    have h5n : 5 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _
    have h5E : 5 ∣ (sn - 2 * n) := Nat.dvd_sub h5 (dvd_mul_of_dvd_right h5n 2)
    rcases hE_or with h | h | h <;> rw [h] at h5E <;> norm_num at h5E
  have h13_sn : 13 ∣ sn := by
    dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right 13 _) _) _) _) _
  have hnot13_n : ¬ 13 ∣ n := by
    intro h13
    have h13E : 13 ∣ (sn - 2 * n) := Nat.dvd_sub h13_sn (dvd_mul_of_dvd_right h13 2)
    rcases hE_or with h | h | h <;> rw [h] at h13E <;> norm_num at h13E
  have hp3_ne13 : p3 ≠ 13 := by
    intro h13; apply hnot13_n; dsimp [n]; rw [h13]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _) _
  have hp4_ne13 : p4 ≠ 13 := by
    intro h13; apply hnot13_n; dsimp [n]; rw [h13]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _
  have hp3_no13 : p3 ∈ P3_NO13 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (exfalso; exact hp3_ne13 rfl) | decide
  have hp3_11 : 11 ≤ p3 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hp3_ge17_ndvd : 17 ≤ p3 → (13 * powSum 5 e5) % p3 ≠ 0 := by
    intro h17 h0
    have hpn : p3 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self p3 (by omega)) _) _) _) _
    have hpsn : p3 ∣ sn := by
      dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _) _
    have hpE : p3 ∣ (sn - 2 * n) := Nat.dvd_sub hpsn (dvd_mul_of_dvd_right hpn 2)
    simp only [P3_NO13, List.mem_cons, List.not_mem_nil, or_false] at hp3_no13
    rcases hp3_no13 with rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    all_goals (rcases hE_or with h | h | h <;> rw [h] at hpE <;> norm_num at hpE)
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hodd_fac : ∀ a b, (a * b) % 2 = 1 → a % 2 = 1 ∧ b % 2 = 1 := fun a b h => by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rw [Nat.mul_mod, ha, hb] at h <;> omega
  have ⟨hsn5_o, ho6⟩ := hodd_fac _ _ hsn_odd
  have ⟨hsn4_o, ho5⟩ := hodd_fac _ _ hsn5_o
  have ⟨hsn3_o, ho4⟩ := hodd_fac _ _ hsn4_o
  have ⟨hsn2_o, ho3'⟩ := hodd_fac _ _ hsn3_o
  have ⟨_, ho5e⟩ := hodd_fac _ _ hsn2_o
  have he5_ev : e5 % 2 = 0 := by have := powSum_odd_mod2 (by decide : 5 % 2 = 1) e5; omega
  have he3'_ev : e3' % 2 = 0 := by have := powSum_odd_mod2 hp3_odd e3'; omega
  have he4_ev : e4 % 2 = 0 := by have := powSum_odd_mod2 hp4_odd e4; omega
  have he5'_ev : e5' % 2 = 0 := by have := powSum_odd_mod2 hp5_odd e5'; omega
  have he6_ev : e6 % 2 = 0 := by have := powSum_odd_mod2 hp6_odd e6; omega
  have hm3_3' : powSum p3 e3' % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have hm5_3' : powSum p3 e3' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have hm3_4 : powSum p4 e4 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have hm5_4 : powSum p4 e4 % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have hm3_5' : powSum p5 e5' % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hm5_5' : powSum p5 e5' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have he5_mem : e5 ∈ E5_EVEN := by interval_cases e5 <;> first | decide | omega
  obtain ⟨m3, hm3⟩ : ∃ m3, e3' = 2 * m3 := ⟨e3' / 2, by omega⟩
  obtain ⟨m4, hm4⟩ : ∃ m4, e4 = 2 * m4 := ⟨e4 / 2, by omega⟩
  obtain ⟨m5, hm5⟩ : ∃ m5, e5' = 2 * m5 := ⟨e5' / 2, by omega⟩
  obtain ⟨m6, hm6⟩ : ∃ m6, e6 = 2 * m6 := ⟨e6 / 2, by omega⟩
  have h34 : p3 + 2 ≤ p4 := by omega
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hq17 : 17 ≤ p4 := by
    by_contra hlt; have : p4 = 13 ∨ p4 = 15 := by omega
    rcases this with h | h
    · exact hp4_ne13 h
    · subst h; exact absurd hp4 (by decide)
  have hr19 : 19 ≤ p5 := by omega
  have hs23 : 23 ≤ p6 := by
    by_contra hlt; have : p6 = 21 := by omega
    subst this; exact absurd hp6 (by decide)
  have hsq_le : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a * a ≤ a ^ (2 * b) := fun {a b} ha hb => by
    rw [← pow_two]; exact Nat.pow_le_pow_right ha (by omega)
  have hp6_sq : (p5 + 2) * (p5 + 2) ≤ p6 ^ e6 :=
    le_trans (Nat.mul_le_mul h56 h56) (hm6 ▸ hsq_le hp6.pos (by omega))
  have hp5_sq : (p4 + 2) * (p4 + 2) ≤ p5 ^ e5' :=
    le_trans (Nat.mul_le_mul h45 h45) (hm5 ▸ hsq_le hp5.pos (by omega))
  have hp4_sq : (p3 + 2) * (p3 + 2) ≤ p4 ^ e4 :=
    le_trans (Nat.mul_le_mul h34 h34) (hm4 ▸ hsq_le hp4.pos (by omega))
  have hlim_raw : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIMIT := hlim
  have hlim_5 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * (p5 + 2) * (p5 + 2) < LIMIT := by
    have h0 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * ((p5 + 2) * (p5 + 2)) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hp6_sq) hlim_raw
    linarith only [h0, show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * (p5 + 2) * (p5 + 2) =
      9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * ((p5 + 2) * (p5 + 2)) by ring]
  have hlim_5_1 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 * p5 * (p5 + 2) * (p5 + 2) < LIMIT := by
    have h0 : p5 * p5 ≤ p5 ^ e5' := hm5 ▸ hsq_le hp5.pos (by omega)
    have h1 := Nat.mul_le_mul_right ((p5 + 2) * (p5 + 2))
      (Nat.mul_le_mul_left (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4) h0)
    linarith only [h1, hlim_5,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 * p5 * (p5 + 2) * (p5 + 2) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p5 * p5) * ((p5 + 2) * (p5 + 2)) by ring,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * (p5 + 2) * (p5 + 2) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * ((p5 + 2) * (p5 + 2)) by ring]
  have hlim_4 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) < LIMIT := by
    have h1 : (p4 + 2) * (p4 + 2) * ((p4 + 4) * (p4 + 4)) ≤ p5 ^ e5' * p6 ^ e6 :=
      Nat.mul_le_mul hp5_sq (le_trans (Nat.mul_le_mul (by omega) (by omega)) hp6_sq)
    have h2 := Nat.mul_le_mul_left (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4) h1
    linarith only [h2, hlim_raw,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * ((p4 + 2) * (p4 + 2) * ((p4 + 4) * (p4 + 4))) by ring,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p5 ^ e5' * p6 ^ e6) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 by ring]
  have hlim_4_1 : 9 * 5 ^ e5 * p3 ^ e3' * p4 * p4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) < LIMIT := by
    have h0 : p4 * p4 ≤ p4 ^ e4 := hm4 ▸ hsq_le hp4.pos (by omega)
    have h1 := Nat.mul_le_mul_right ((p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4))
      (Nat.mul_le_mul_left (9 * 5 ^ e5 * p3 ^ e3') h0)
    linarith only [h1, hlim_4,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 * p4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) =
        9 * 5 ^ e5 * p3 ^ e3' * (p4 * p4) * ((p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4)) by ring,
      show 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * ((p4 + 2) * (p4 + 2) * (p4 + 4) * (p4 + 4)) by ring]
  have hlim_3 : 9 * 5 ^ e5 * p3 ^ e3' * (p3 + 2) * (p3 + 2) * (p3 + 4) * (p3 + 4) * (p3 + 6) * (p3 + 6) < LIMIT := by
    have h1 : (p3 + 2) * (p3 + 2) * ((p3 + 4) * (p3 + 4)) * ((p3 + 6) * (p3 + 6)) ≤ p4 ^ e4 * p5 ^ e5' * p6 ^ e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp4_sq (le_trans (Nat.mul_le_mul (by omega) (by omega)) hp5_sq))
        (le_trans (Nat.mul_le_mul (by omega) (by omega)) hp6_sq)
    have h2 := Nat.mul_le_mul_left (9 * 5 ^ e5 * p3 ^ e3') h1
    linarith only [h2, hlim_raw,
      show 9 * 5 ^ e5 * p3 ^ e3' * (p3 + 2) * (p3 + 2) * (p3 + 4) * (p3 + 4) * (p3 + 6) * (p3 + 6) =
        9 * 5 ^ e5 * p3 ^ e3' * ((p3 + 2) * (p3 + 2) * ((p3 + 4) * (p3 + 4)) * ((p3 + 6) * (p3 + 6))) by ring,
      show 9 * 5 ^ e5 * p3 ^ e3' * (p4 ^ e4 * p5 ^ e5' * p6 ^ e6) =
        9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 by ring]
  have hlim_2 : 9 * 5 ^ e5 * 11 * 11 * 17 * 17 * 19 * 19 * 23 * 23 < LIMIT := by
    have h1 : 11 * 11 ≤ p3 ^ e3' := le_trans (Nat.mul_le_mul hp3_11 hp3_11) (hm3 ▸ hsq_le hp3.pos (by omega))
    have h2 : 17 * 17 ≤ p4 ^ e4 := le_trans (Nat.mul_le_mul hq17 hq17) (hm4 ▸ hsq_le hp4.pos (by omega))
    have h3 : 19 * 19 ≤ p5 ^ e5' := le_trans (Nat.mul_le_mul hr19 hr19) (hm5 ▸ hsq_le hp5.pos (by omega))
    have h4 : 23 * 23 ≤ p6 ^ e6 := le_trans (Nat.mul_le_mul hs23 hs23) (hm6 ▸ hsq_le hp6.pos (by omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 5 ^ e5) h1) h2) h3) h4
    linarith only [hmul, hlim_raw,
      show 9 * 5 ^ e5 * 11 * 11 * 17 * 17 * 19 * 19 * 23 * 23 =
        9 * 5 ^ e5 * (11 * 11) * (17 * 17) * (19 * 19) * (23 * 23) by ring]
  have hall := ok_w6h2_sq
  simp only [checkSqAll, List.all_eq_true] at hall
  have hc2 := hall e5 he5_mem
  rw [ble_false hlim_2] at hc2; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hc2
  have hc3 := hc2 p3 hp3_no13
  have hf3 : (Nat.blt (p3Max e5) p3 || (Nat.ble 17 p3 && Nat.beq ((13 * powSum 5 e5) % p3) 0)) = false := by
    by_cases h17 : 17 ≤ p3
    · simp [blt_false hp3_le, beq_false (hp3_ge17_ndvd h17)]
    · simp [blt_false hp3_le, ble_false (by omega : p3 < 17)]
  rw [hf3] at hc3; simp only [Bool.false_eq_true, ↓reduceIte] at hc3
  have hst3 : checkSqP3Pow (9 * 5 ^ e5) (13 * powSum 5 e5) p3 10 (p3 ^ (2 * 1)) (powSum p3 (2 * 1)) = true := by
    have ha : p3 ^ (2 * 1) = p3 * p3 := by ring
    have hb : powSum p3 (2 * 1) = p3 * p3 + p3 + 1 := by simp [powSum]; ring
    rw [ha, hb]; exact hc3
  have hw3 := checkSqP3Pow_sound 10 hp3.pos hst3 m3 (by omega) (hm3 ▸ hlim_3) (hm3 ▸ hm3_3') (hm3 ▸ hm5_3')
  rw [← hm3] at hw3
  simp only [checkSqW3] at hw3
  rw [ble_false (by omega)] at hw3; simp only [Bool.false_eq_true, ↓reduceIte] at hw3
  set w3 := 9 * 5 ^ e5 * p3 ^ e3'
  set s3 := 13 * powSum 5 e5 * powSum p3 e3'
  set d3 := 2 * w3 - s3
  have hp4_low : s3 / d3 + 1 ≤ p4 := div_add_one_le_of_lt (by omega) (deficient_lower_p hp4.pos he4 hdef3 hdef4)
  have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
    (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab
  have htail3 := d_bound_tail3 hdef3 (by omega) hab3
  have hp4_ub : p4 ≤ 3 * s3 / d3 + 1 := le_div_add_one_of_mul_lt (by omega) htail3
  have hmem4 : p4 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp4 (by omega)
  have hp4_11 : p4 % 11 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp4).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hp4_13 : p4 % 13 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp4).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hlo4 : max (p3 + 2) (s3 / d3 + 1) ≤ p4 := max_le h34 hp4_low
  have hst4 := checkSqP4Loop_sound 8 (by omega) hw3 p4
    (le_trans (Nat.div_mul_le_self _ 210) hlo4) hlo4 hp4_ub hmem4 hp4_11 hp4_13 hlim_4_1
  have hw4 := checkSqP4Pow_sound 8 hp4.pos hst4 m4 (by omega) (hm4 ▸ hlim_4) (hm4 ▸ hm3_4) (hm4 ▸ hm5_4)
  rw [← hm4] at hw4
  simp only [checkSqW4] at hw4
  rw [ble_false (by omega)] at hw4; simp only [Bool.false_eq_true, ↓reduceIte] at hw4
  set w4 := w3 * p4 ^ e4
  set s4 := s3 * powSum p4 e4
  set d4 := 2 * w4 - s4
  have hp5_low : s4 / d4 + 1 ≤ p5 := div_add_one_le_of_lt (by omega) (deficient_lower_p hp5.pos he5' hdef4 hdef5)
  have hab2 := ab_tail2 hp5.one_lt hp6.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2) le_rfl h56 hab
  have htail2 := d_bound_tail2 hdef4 (by omega) hab2
  have hp5_ub : p5 ≤ 2 * s4 / d4 + 1 := le_div_add_one_of_mul_lt (by omega) htail2
  have hmem5 : p5 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp5 (by omega)
  have hp5_11 : p5 % 11 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hp5_13 : p5 % 13 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hlo5 : max (p4 + 2) (s4 / d4 + 1) ≤ p5 := max_le h45 hp5_low
  have hst5 := checkSqP5Loop_sound 10 (by omega) hw4 p5
    (le_trans (Nat.div_mul_le_self _ 210) hlo5) hlo5 hp5_ub hmem5 hp5_11 hp5_13 hlim_5_1
  have hw5 := checkSqP5Pow_sound 8 hp5.pos hst5 m5 (by omega) (hm5 ▸ hlim_5) (hm5 ▸ hm3_5') (hm5 ▸ hm5_5')
  rw [← hm5] at hw5
  have hres := checkSqW5_sound hp6 hp56 (by omega) hdef5 (hm6 ▸ hlim) (hm6 ▸ hab) (hm6 ▸ hdef_prev) hw5
  rw [← hm6] at hres
  exact hbad hres

/- ### 3.4: Ruling out `E = 36` when `p3 = 29` and `37 ≤ p4` (`ok_w6h2_e36`) -/

def checkE36_E6Pow (w5 s5 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6) then true
    else if Nat.blt (2 * w5 * pe6) (s5 * s6p) then
      if Nat.beq (s6p % 5) 0 then true
      else !Nat.beq (s5 * s6p - 2 * w5 * pe6) 36
    else
      checkE36_E6Pow w5 s5 q fuel (pe6 * q) (s6p * q + 1)

def checkW5_E36 (w5 s5 p5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    let ok1 :=
      if Nat.ble s5 36 || !Nat.beq ((s5 - 36) % d5) 0 then true
      else
        let q := (s5 - 36) / d5
        Nat.ble q p5 || Nat.ble LIMIT (w5 * q) || Nat.beq (q % 2) 0 ||
          Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 5) 4 || Nat.beq (q % 7) 0
    let ok2 :=
      if Nat.ble LIMIT (w5 * p5 * p5) || Nat.beq ((2 * w5) % d5) 0 then true
      else
        let q := (2 * w5) / d5
        if Nat.ble q p5 || Nat.ble LIMIT (w5 * q * q) then true
        else checkE36_E6Pow w5 s5 q 10 (q * q) (q * q + q + 1)
    ok1 && ok2

def checkE36_P5Pow (w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (p5 + 2)) then true
    else
      (if Nat.beq (s5p % 5) 0 then true
       else checkW5_E36 (w4 * pe5) (s4 * s5p) p5) &&
      checkE36_P5Pow w4 s4 p5 fuel (pe5 * p5) (s5p * p5 + 1)

def checkE36_P5Loop (w4 s4 lo5 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w4 * base * (base + 2)) || Nat.blt ub5 base then true
    else
      (MOD210_COP.all fun r =>
        let p5 := base + r
        if Nat.blt p5 lo5 || Nat.blt ub5 p5 || Nat.ble LIMIT (w4 * p5 * (p5 + 2)) then true
        else checkE36_P5Pow w4 s4 p5 12 p5 (p5 + 1)) &&
      checkE36_P5Loop w4 s4 lo5 ub5 fuel (base + 210)

def checkE36_W4 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let lo5 := max (p4 + 2) (s4 / d4 + 1)
    let ub5 := 2 * s4 / d4 + 1
    checkE36_P5Loop w4 s4 lo5 ub5 5 ((lo5 / 210) * 210)

def checkE36_P4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 4)) then true
    else
      (if Nat.beq (s4p % 5) 0 then true
       else checkE36_W4 (w3 * pe4) (s3 * s4p) p4) &&
      checkE36_P4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkE36_P4Loop (w3 s3 lo4 ub4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w3 * base * (base + 2) * (base + 4)) || Nat.blt ub4 base then true
    else
      (MOD210_COP.all fun r =>
        let p4 := base + r
        if Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
           Nat.ble LIMIT (w3 * p4 * (p4 + 2) * (p4 + 4)) ||
           Nat.ble (s3 * p4 * (p4 + 2) * (p4 + 4)) (2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3)) then true
        else checkE36_P4Pow w3 s3 p4 12 p4 (p4 + 1)) &&
      checkE36_P4Loop w3 s3 lo4 ub4 fuel (base + 210)

def checkE36_W3 (w3 s3 : ℕ) : Bool :=
  if Nat.ble (2 * w3) s3 then true
  else
    let d3 := 2 * w3 - s3
    let lo4 := max 37 (s3 / d3 + 1)
    let ub4 := 3 * s3 / d3 + 1
    checkE36_P4Loop w3 s3 lo4 ub4 5 ((lo4 / 210) * 210)

def checkE36_P3Pow (w2 s2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * 37 * 41 * 43) then true
    else
      (if Nat.beq (s3p % 5) 0 then true
       else checkE36_W3 (w2 * pe3) (s2 * s3p)) &&
      checkE36_P3Pow w2 s2 fuel (pe3 * 29) (s3p * 29 + 1)

def checkE36All : Bool :=
  E5_ALL.all fun e5 =>
    checkE36_P3Pow (9 * 5 ^ e5) (13 * powSum 5 e5) 15 29 30

theorem ok_w6h2_e36 : checkE36All = true := by decide +kernel

lemma checkE36_E6Pow_sound : ∀ (fuel : ℕ) {w5 s5 q k : ℕ},
    1 ≤ q → checkE36_E6Pow w5 s5 q fuel (q ^ k) (powSum q k) = true →
    ∀ e6, k ≤ e6 → w5 * q ^ e6 < LIMIT →
    2 * (w5 * q ^ e6) < s5 * powSum q e6 →
    (∀ j, j < e6 → s5 * powSum q j < 2 * (w5 * q ^ j)) →
    powSum q e6 % 5 ≠ 0 →
    s5 * powSum q e6 - 2 * (w5 * q ^ e6) ≠ 36
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [checkE36_E6Pow] at h
  | fuel + 1, w5, s5, q, k, hq1, h, e6, hke, hlim, hab, hdef_prev, hm5 => by
    simp only [checkE36_E6Pow] at h
    have hlim_k : w5 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e6 = k
    · subst heq
      have hblt : Nat.blt (2 * w5 * q ^ e6) (s5 * powSum q e6) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      rw [beq_false hm5] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      have hmul : 2 * w5 * q ^ e6 = 2 * (w5 * q ^ e6) := by ring
      rw [hmul] at h
      intro h36; rw [h36] at h; exact absurd h (by decide)
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w5 * q ^ k) (s5 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE36_E6Pow w5 s5 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE36_E6Pow_sound fuel hq1 hnext e6 (by omega) hlim hab hdef_prev hm5

lemma checkW5_E36_sound {w5 s5 p5 p6 e6 : ℕ} (hp6 : p6.Prime) (hp56 : p5 < p6) (hp6_7 : 7 < p6)
    (he6 : 1 ≤ e6) (hs5_36 : 36 < s5) (hdef5 : s5 < 2 * w5) (hlim : w5 * p6 ^ e6 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6) < s5 * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 → s5 * powSum p6 j < 2 * (w5 * p6 ^ j))
    (hm5 : powSum p6 e6 % 5 ≠ 0)
    (hchk : checkW5_E36 w5 s5 p5 = true) :
    s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) ≠ 36 := by
  simp only [checkW5_E36] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  by_cases he6_1 : e6 = 1
  · subst he6_1
    have hps1 : powSum p6 1 = p6 + 1 := by simp [powSum]
    rw [hps1] at hm5 ⊢
    rw [pow_one] at hlim ⊢
    intro h36
    have hmul : d5 * p6 = s5 - 36 := by
      have : s5 + d5 = 2 * w5 := by omega
      have h1 : 2 * (w5 * p6) = s5 * p6 + d5 * p6 := by
        calc 2 * (w5 * p6) = (2 * w5) * p6 := by ring
          _ = (s5 + d5) * p6 := by rw [this]
          _ = s5 * p6 + d5 * p6 := by ring
      have h2 : s5 * (p6 + 1) = s5 * p6 + s5 := by ring
      omega
    have hmod : (s5 - 36) % d5 = 0 := by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p6 d5
    have hdiv : (s5 - 36) / d5 = p6 := by rw [← hmul, Nat.mul_div_right p6 hd5_pos]
    have h1 := hchk.1
    have hc : (Nat.ble s5 36 || !Nat.beq ((s5 - 36) % d5) 0) = false := by
      simp [ble_false hs5_36, hmod]
    rw [hc] at h1; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at h1
    have hns := prime_not_dvd_small hp6 hp6_7
    have hp6_m5 : p6 % 5 ≠ 4 := by omega
    have hbad : (Nat.ble p6 p5 || Nat.ble LIMIT (w5 * p6) || Nat.beq (p6 % 2) 0 ||
        Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 5) 4 || Nat.beq (p6 % 7) 0) = false := by
      simp [ble_false hp56, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
        beq_false hns.2.2.1, beq_false hp6_m5, beq_false hns.2.2.2]
    rw [hbad] at h1; exact Bool.false_ne_true h1
  · have he6_2 : 2 ≤ e6 := by omega
    have huq : d5 * p6 < 2 * w5 ∧ 2 * w5 < d5 * (p6 + 1) :=
      unique_q_bounds hp6 he6_2 hdef5 hab (hdef_prev (e6 - 1) (by omega))
    obtain ⟨hmod_ne, hp6_eq⟩ := unique_q_eq hd5_pos huq.1 huq.2
    have hlim2 : w5 * p6 * p6 < LIMIT := by
      have h1 : p6 * p6 ≤ p6 ^ e6 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp6.pos he6_2
      have h2 := Nat.mul_le_mul_left w5 h1
      linarith only [h2, hlim, show w5 * p6 * p6 = w5 * (p6 * p6) by ring]
    have hlim_p5 : w5 * p5 * p5 < LIMIT := by
      have h1 : p5 * p5 ≤ p6 * p6 := Nat.mul_le_mul (le_of_lt hp56) (le_of_lt hp56)
      have h2 := Nat.mul_le_mul_left w5 h1
      linarith only [h2, hlim2, show w5 * p5 * p5 = w5 * (p5 * p5) by ring, show w5 * p6 * p6 = w5 * (p6 * p6) by ring]
    have h2 := hchk.2
    have hf1 : (Nat.ble LIMIT (w5 * p5 * p5) || Nat.beq ((2 * w5) % d5) 0) = false := by
      simp [ble_false hlim_p5, beq_false hmod_ne]
    rw [hf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [← hp6_eq] at h2
    have hf2 : (Nat.ble p6 p5 || Nat.ble LIMIT (w5 * p6 * p6)) = false := by
      simp [ble_false hp56, ble_false hlim2]
    rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE36_E6Pow w5 s5 p6 10 (p6 ^ 2) (powSum p6 2) = true := by
      have ha : p6 ^ 2 = p6 * p6 := by ring
      have hb : powSum p6 2 = p6 * p6 + p6 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE36_E6Pow_sound 10 hp6.pos hstart e6 he6_2 hlim hab hdef_prev hm5

lemma checkE36_P5Pow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkE36_P5Pow w4 s4 p5 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5', k ≤ e5' → w4 * p5 ^ e5' * (p5 + 2) < LIMIT → powSum p5 e5' % 5 ≠ 0 →
    checkW5_E36 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkE36_P5Pow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, e5', hke, hlim, hm5 => by
    simp only [checkE36_P5Pow] at h
    have hlim_k : w4 * p5 ^ k * (p5 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5' = k
    · subst heq; have h1 := h.1; rw [beq_false hm5] at h1; simpa using h1
    · have hnext : checkE36_P5Pow w4 s4 p5 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE36_P5Pow_sound fuel hp5 hnext e5' (by omega) hlim hm5

lemma checkE36_P5Loop_sound : ∀ (fuel : ℕ) {w4 s4 lo5 ub5 base : ℕ},
    base % 210 = 0 → checkE36_P5Loop w4 s4 lo5 ub5 fuel base = true →
    ∀ p5, base ≤ p5 → lo5 ≤ p5 → p5 ≤ ub5 → p5 % 210 ∈ MOD210_COP →
    w4 * p5 * (p5 + 2) < LIMIT →
    checkE36_P5Pow w4 s4 p5 12 (p5 ^ 1) (powSum p5 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [checkE36_P5Loop] at h
  | fuel + 1, w4, s4, lo5, ub5, base, hdiv, h, p5, hbp, hlo, hub, hmem, hlim => by
    simp only [checkE36_P5Loop] at h
    have hlim_b : w4 * base * (base + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hbp) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w4 * base * (base + 2)) || Nat.blt ub5 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub5)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p5 < base + 210
    · have hp5_eq : base + p5 % 210 = p5 := by omega
      have hr := h.1 (p5 % 210) hmem
      rw [hp5_eq] at hr
      have h2 : (Nat.blt p5 lo5 || Nat.blt ub5 p5 || Nat.ble LIMIT (w4 * p5 * (p5 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      simpa [powSum] using hr
    · exact checkE36_P5Loop_sound fuel (by omega) h.2 p5 (by omega) hlo hub hmem hlim

lemma checkE36_P4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkE36_P4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT → powSum p4 e4 % 5 ≠ 0 →
    checkE36_W4 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkE36_P4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hm5 => by
    simp only [checkE36_P4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) * (p4 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq; have h1 := h.1; rw [beq_false hm5] at h1; simpa using h1
    · have hnext : checkE36_P4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE36_P4Pow_sound fuel hp4 hnext e4 (by omega) hlim hm5

lemma checkE36_P4Loop_sound : ∀ (fuel : ℕ) {w3 s3 lo4 ub4 base : ℕ},
    base % 210 = 0 → checkE36_P4Loop w3 s3 lo4 ub4 fuel base = true →
    ∀ p4, base ≤ p4 → lo4 ≤ p4 → p4 ≤ ub4 → p4 % 210 ∈ MOD210_COP →
    w3 * p4 * (p4 + 2) * (p4 + 4) < LIMIT →
    2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3) < s3 * p4 * (p4 + 2) * (p4 + 4) →
    checkE36_P4Pow w3 s3 p4 12 (p4 ^ 1) (powSum p4 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE36_P4Loop] at h
  | fuel + 1, w3, s3, lo4, ub4, base, hdiv, h, p4, hbp, hlo, hub, hmem, hlim, hab3 => by
    simp only [checkE36_P4Loop] at h
    have hlim_b : w3 * base * (base + 2) * (base + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w3 hbp) (by omega)) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w3 * base * (base + 2) * (base + 4)) || Nat.blt ub4 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub4)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p4 < base + 210
    · have hp4_eq : base + p4 % 210 = p4 := by omega
      have hr := h.1 (p4 % 210) hmem
      rw [hp4_eq] at hr
      have h2 : (Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
          Nat.ble LIMIT (w3 * p4 * (p4 + 2) * (p4 + 4)) ||
          Nat.ble (s3 * p4 * (p4 + 2) * (p4 + 4)) (2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3))) = false := by
        simp [blt_false hlo, blt_false hub, ble_false hlim, ble_false hab3]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      simpa [powSum] using hr
    · exact checkE36_P4Loop_sound fuel (by omega) h.2 p4 (by omega) hlo hub hmem hlim hab3

lemma checkE36_P3Pow_sound : ∀ (fuel : ℕ) {w2 s2 k : ℕ},
    checkE36_P3Pow w2 s2 fuel (29 ^ k) (powSum 29 k) = true →
    ∀ e3', k ≤ e3' → w2 * 29 ^ e3' * 37 * 41 * 43 < LIMIT → powSum 29 e3' % 5 ≠ 0 →
    checkE36_W3 (w2 * 29 ^ e3') (s2 * powSum 29 e3') = true
  | 0, _, _, _, h, _, _, _, _ => by simp [checkE36_P3Pow] at h
  | fuel + 1, w2, s2, k, h, e3', hke, hlim, hm5 => by
    simp only [checkE36_P3Pow] at h
    have hlim_k : w2 * 29 ^ k * 37 * 41 * 43 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 29) hke))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3' = k
    · subst heq; have h1 := h.1; rw [beq_false hm5] at h1; simpa using h1
    · have hnext : checkE36_P3Pow w2 s2 fuel (29 ^ (k + 1)) (powSum 29 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE36_P3Pow_sound fuel hnext e3' (by omega) hlim hm5

lemma w6h2_e36_not_36 {e5 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (he5_lo : 2 ≤ e5) (he5_hi : e5 ≤ 22)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_37 : 37 ≤ p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hlim : 9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIMIT)
    (hdef3 : 13 * powSum 5 e5 * powSum 29 e3' < 2 * (9 * 5 ^ e5 * 29 ^ e3'))
    (hdef4 : 13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 <
      2 * (9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4))
    (hdef5 : 13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' <
      2 * (9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5'))
    (hab : 2 * (9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) <
      13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 →
      13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 j <
      2 * (9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ j)) :
    13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 36 := by
  set n := 9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6
  set sn := 13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6
  intro h36
  have hnot5 : ¬ 5 ∣ sn := by
    intro h5
    have h5n : 5 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _
    have h5E : 5 ∣ (sn - 2 * n) := Nat.dvd_sub h5 (dvd_mul_of_dvd_right h5n 2)
    rw [h36] at h5E; norm_num at h5E
  have hm5_3' : powSum 29 e3' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have hm5_4 : powSum p4 e4 % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have hm5_5' : powSum p5 e5' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hm5_6 : powSum p6 e6 % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  have he5_mem : e5 ∈ E5_ALL := by interval_cases e5 <;> decide
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hr41 : 41 ≤ p5 := by
    by_contra hlt; have : p5 = 39 := by omega
    subst this; exact absurd hp5 (by decide)
  have hs43 : 43 ≤ p6 := by omega
  have hlim3 : 9 * 5 ^ e5 * 29 ^ e3' * 37 * 41 * 43 < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans hp4_37 (Nat.le_self_pow (by omega) p4)))
      (le_trans hr41 (Nat.le_self_pow (by omega) p5)))
      (le_trans hs43 (Nat.le_self_pow (by omega) p6))) hlim
  have hlim4 : 9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans h45 (Nat.le_self_pow (by omega) p5)))
      (le_trans (by omega) (Nat.le_self_pow (by omega) p6))) hlim
  have hlim4_1 : 9 * 5 ^ e5 * 29 ^ e3' * p4 * (p4 + 2) * (p4 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p4)))) hlim4
  have hlim5 : 9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 ^ e5' * (p5 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans h56 (Nat.le_self_pow (by omega) p6))) hlim
  have hlim5_1 : 9 * 5 ^ e5 * 29 ^ e3' * p4 ^ e4 * p5 * (p5 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p5))) hlim5
  have hall := List.all_eq_true.mp ok_w6h2_e36 e5 he5_mem
  have hst3 : checkE36_P3Pow (9 * 5 ^ e5) (13 * powSum 5 e5) 15 (29 ^ 1) (powSum 29 1) = true := by
    simpa [powSum] using hall
  have hw3 := checkE36_P3Pow_sound 15 hst3 e3' he3' hlim3 hm5_3'
  simp only [checkE36_W3] at hw3
  rw [ble_false (by omega)] at hw3; simp only [Bool.false_eq_true, ↓reduceIte] at hw3
  set w3 := 9 * 5 ^ e5 * 29 ^ e3'
  set s3 := 13 * powSum 5 e5 * powSum 29 e3'
  set d3 := 2 * w3 - s3
  have hp4_low : s3 / d3 + 1 ≤ p4 := div_add_one_le_of_lt (by omega) (deficient_lower_p hp4.pos he4 hdef3 hdef4)
  have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
    (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab
  have htail3 := d_bound_tail3 hdef3 (by omega) hab3
  have hp4_ub : p4 ≤ 3 * s3 / d3 + 1 := le_div_add_one_of_mul_lt (by omega) htail3
  have hmem4 : p4 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp4 (by omega)
  have hlo4 : max 37 (s3 / d3 + 1) ≤ p4 := max_le hp4_37 hp4_low
  have hab3' : 2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3) < s3 * p4 * (p4 + 2) * (p4 + 4) := by
    have ha : (p4 + 2) - 1 = p4 + 1 := by omega
    have hb : (p4 + 4) - 1 = p4 + 3 := by omega
    rw [ha, hb] at hab3
    simpa only [w3, s3] using hab3
  have hp4pow := checkE36_P4Loop_sound 5 (by omega) hw3 p4
    (le_trans (Nat.div_mul_le_self _ 210) hlo4) hlo4 hp4_ub hmem4 hlim4_1 hab3'
  have hw4 := checkE36_P4Pow_sound 12 hp4.pos hp4pow e4 he4 hlim4 hm5_4
  simp only [checkE36_W4] at hw4
  rw [ble_false (by omega)] at hw4; simp only [Bool.false_eq_true, ↓reduceIte] at hw4
  set w4 := w3 * p4 ^ e4
  set s4 := s3 * powSum p4 e4
  set d4 := 2 * w4 - s4
  have hp5_low : s4 / d4 + 1 ≤ p5 := div_add_one_le_of_lt (by omega) (deficient_lower_p hp5.pos he5' hdef4 hdef5)
  have hab2 := ab_tail2 hp5.one_lt hp6.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2) le_rfl h56 hab
  have htail2 := d_bound_tail2 hdef4 (by omega) hab2
  have hp5_ub : p5 ≤ 2 * s4 / d4 + 1 := le_div_add_one_of_mul_lt (by omega) htail2
  have hmem5 : p5 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp5 (by omega)
  have hlo5 : max (p4 + 2) (s4 / d4 + 1) ≤ p5 := max_le h45 hp5_low
  have hp5pow := checkE36_P5Loop_sound 5 (by omega) hw4 p5
    (le_trans (Nat.div_mul_le_self _ 210) hlo5) hlo5 hp5_ub hmem5 hlim5_1
  have hw5 := checkE36_P5Pow_sound 12 hp5.pos hp5pow e5' he5' hlim5 hm5_5'
  have hs5_36 : 36 < s4 * powSum p5 e5' := by
    have hps5 : 31 ≤ powSum 5 e5 := le_trans (by decide : 31 ≤ powSum 5 2) (powSum_mono_right (by decide) he5_lo)
    have h1 : 13 * 31 ≤ 13 * powSum 5 e5 := Nat.mul_le_mul_left 13 hps5
    have h2 : 13 * powSum 5 e5 ≤ s4 * powSum p5 e5' := by
      dsimp [s4, s3]
      calc 13 * powSum 5 e5
          ≤ 13 * powSum 5 e5 * powSum 29 e3' := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
        _ ≤ 13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
        _ ≤ 13 * powSum 5 e5 * powSum 29 e3' * powSum p4 e4 * powSum p5 e5' :=
            Nat.le_mul_of_pos_right _ (powSum_pos _ _)
    omega
  exact checkW5_E36_sound hp6 hp56 (by omega) he6 hs5_36 hdef5 hlim hab hdef_prev hm5_6 hw5 h36

/- ## Section 4: Partitioned kernel verification ruling out `E ∈ {2, 22}` when `3 ∤ sigma 1 n ∧ 5 ∤ sigma 1 n` -/

def checkE6Pow22 (w5 s5 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6) then true
    else if Nat.blt (2 * w5 * pe6) (s5 * s6p) then
      if Nat.beq (s6p % 3) 0 || Nat.beq (s6p % 5) 0 then true
      else
        let ex := s5 * s6p - 2 * w5 * pe6
        !Nat.beq ex 2 && !Nat.beq ex 22
    else
      checkE6Pow22 w5 s5 q fuel (pe6 * q) (s6p * q + 1)

def checkW5_E1 (w5 s5 p5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    let ok2 :=
      if Nat.ble s5 2 || !Nat.beq ((s5 - 2) % d5) 0 then true
      else
        let q := (s5 - 2) / d5
        Nat.ble q p5 || Nat.ble LIMIT (w5 * q) || Nat.beq (q % 2) 0 ||
          !Nat.beq (q % 3) 1 || Nat.beq (q % 5) 0 || Nat.beq (q % 5) 4 || Nat.beq (q % 7) 0
    let ok22 :=
      if Nat.ble s5 22 || !Nat.beq ((s5 - 22) % d5) 0 then true
      else
        let q := (s5 - 22) / d5
        Nat.ble q p5 || Nat.ble LIMIT (w5 * q) || Nat.beq (q % 2) 0 ||
          !Nat.beq (q % 3) 1 || Nat.beq (q % 5) 0 || Nat.beq (q % 5) 4 || Nat.beq (q % 7) 0
    ok2 && ok22

def checkW5_E2 (w5 s5 p5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    if Nat.ble LIMIT (w5 * p5 * p5) || Nat.beq ((2 * w5) % d5) 0 then true
    else
      let q := (2 * w5) / d5
      if Nat.ble q p5 || Nat.ble LIMIT (w5 * q * q) then true
      else checkE6Pow22 w5 s5 q 10 (q * q) (q * q + q + 1)

def checkE22_P5A (w4 s4 lo5 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w4 * base * (base + 2)) || Nat.blt ub5 base then true
    else
      (MOD210_E1.all fun r =>
        let p5 := base + r
        if Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
           Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
           Nat.ble LIMIT (w4 * p5 * (p5 + 2)) then true
        else
          let w5 := w4 * p5
          let s5 := s4 * (p5 + 1)
          if Nat.ble (2 * w5) s5 || Nat.beq (s5 % 5) 2 then true
          else
            let d5 := 2 * w5 - s5
            if Nat.ble (LIMIT * d5) (w5 * (s5 - 22)) then true
            else checkW5_E1 w5 s5 p5) &&
      checkE22_P5A w4 s4 lo5 ub5 fuel (base + 210)

def checkE22_P5B (w4 s4 lo5 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w4 * base * (base + 2) * (base + 2)) || Nat.blt ub5 base then true
    else
      (MOD210_E1.all fun r =>
        let p5 := base + r
        if Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
           Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
           Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 2)) then true
        else checkW5_E2 (w4 * p5) (s4 * (p5 + 1)) p5) &&
      checkE22_P5B w4 s4 lo5 ub5 fuel (base + 210)

def checkE22_P5CPow (w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (p5 + 2)) then true
    else
      (if Nat.beq (s5p % 3) 0 || Nat.beq (s5p % 5) 0 then true
       else
         let w5 := w4 * pe5
         let s5 := s4 * s5p
         if Nat.ble (2 * w5) s5 then true
         else
           let d5 := 2 * w5 - s5
           if Nat.ble (LIMIT * d5) (w5 * (s5 - 22)) then true
           else checkW5_E1 w5 s5 p5 && checkW5_E2 w5 s5 p5) &&
      checkE22_P5CPow w4 s4 p5 fuel (pe5 * p5) (s5p * p5 + 1)

def checkE22_P5C (w4 s4 lo5 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w4 * base * base * (base + 2)) || Nat.blt ub5 base then true
    else
      (MOD210_COP.all fun r =>
        let p5 := base + r
        if Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
           Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
           Nat.ble LIMIT (w4 * p5 * p5 * (p5 + 2)) then true
        else checkE22_P5CPow w4 s4 p5 12 (p5 * p5) (p5 * p5 + p5 + 1)) &&
      checkE22_P5C w4 s4 lo5 ub5 fuel (base + 210)

def checkE22_W4 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let lo5 := max (p4 + 2) (s4 / d4 + 1)
    let ub5 := 2 * s4 / d4 + 1
    let b0 := (lo5 / 210) * 210
    let okA :=
      if Nat.ble (LIMIT * d4) (w4 * (s4 - 22)) then true
      else
        let B := LIMIT * d4 - w4 * (s4 - 22)
        if Nat.ble (B * B) (4 * (w4 * s4) * (LIMIT * s4)) then true
        else checkE22_P5A w4 s4 lo5 ub5 100 b0
    let okB := checkE22_P5B w4 s4 lo5 ub5 40 b0
    let okC := checkE22_P5C w4 s4 lo5 ub5 40 b0
    okA && okB && okC

def checkE22_P4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 4)) then true
    else
      (if Nat.beq (s4p % 3) 0 || Nat.beq (s4p % 5) 0 then true
       else checkE22_W4 (w3 * pe4) (s3 * s4p) p4) &&
      checkE22_P4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkE22_P4Loop (w3 s3 lo4 ub4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if Nat.ble LIMIT (w3 * base * (base + 2) * (base + 4)) || Nat.blt ub4 base then true
    else
      (MOD210_COP.all fun r =>
        let p4 := base + r
        if Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
           Nat.beq (p4 % 11) 0 || Nat.beq (p4 % 13) 0 || Nat.beq (s3 % p4) 0 ||
           Nat.ble LIMIT (w3 * p4 * (p4 + 2) * (p4 + 4)) ||
           Nat.ble (s3 * p4 * (p4 + 2) * (p4 + 4)) (2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3)) then true
        else checkE22_P4Pow w3 s3 p4 12 p4 (p4 + 1)) &&
      checkE22_P4Loop w3 s3 lo4 ub4 fuel (base + 210)

def checkE22_W3 (w3 s3 p3 : ℕ) : Bool :=
  if Nat.ble (2 * w3) s3 then true
  else
    let d3 := 2 * w3 - s3
    let lo4 := max (p3 + 2) (s3 / d3 + 1)
    let ub4 := 3 * s3 / d3 + 1
    checkE22_P4Loop w3 s3 lo4 ub4 8 ((lo4 / 210) * 210)

def checkE22_P3Pow (w2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) then true
    else
      (if Nat.beq (s3p % 3) 0 || Nat.beq (s3p % 5) 0 then true
       else checkE22_W3 (w2 * pe3) (s2 * s3p) p3) &&
      checkE22_P3Pow w2 s2 p3 fuel (pe3 * p3) (s3p * p3 + 1)

def checkE22_P3All (p3 : ℕ) : Bool :=
  E5_EVEN.all fun e5 =>
    let w2 := 9 * 5 ^ e5
    if Nat.ble LIMIT (w2 * 11 * 17 * 19 * 23) || Nat.blt (p3Max e5) p3 then true
    else
      let s2 := 13 * powSum 5 e5
      if Nat.ble 17 p3 && Nat.beq (s2 % p3) 0 then true
      else checkE22_P3Pow w2 s2 p3 18 p3 (p3 + 1)

theorem ok_w6h2_e22_11 : checkE22_P3All 11 = true := by decide +kernel
theorem ok_w6h2_e22_ge17 : P3_GE17.all checkE22_P3All = true := by decide +kernel

lemma checkE6Pow22_sound : ∀ (fuel : ℕ) {w5 s5 q k : ℕ},
    1 ≤ q → checkE6Pow22 w5 s5 q fuel (q ^ k) (powSum q k) = true →
    ∀ e6, k ≤ e6 → w5 * q ^ e6 < LIMIT →
    2 * (w5 * q ^ e6) < s5 * powSum q e6 →
    (∀ j, j < e6 → s5 * powSum q j < 2 * (w5 * q ^ j)) →
    powSum q e6 % 3 ≠ 0 → powSum q e6 % 5 ≠ 0 →
    s5 * powSum q e6 - 2 * (w5 * q ^ e6) ≠ 2 ∧ s5 * powSum q e6 - 2 * (w5 * q ^ e6) ≠ 22
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE6Pow22] at h
  | fuel + 1, w5, s5, q, k, hq1, h, e6, hke, hlim, hab, hdef_prev, hm3, hm5 => by
    simp only [checkE6Pow22] at h
    have hlim_k : w5 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e6 = k
    · subst heq
      have hblt : Nat.blt (2 * w5 * q ^ e6) (s5 * powSum q e6) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      have hf : (Nat.beq (powSum q e6 % 3) 0 || Nat.beq (powSum q e6 % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w5 * q ^ e6 = 2 * (w5 * q ^ e6) := by ring
      rw [hmul] at h
      exact ⟨fun he => by rw [he] at h; exact absurd h.1 (by decide),
             fun he => by rw [he] at h; exact absurd h.2 (by decide)⟩
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w5 * q ^ k) (s5 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE6Pow22 w5 s5 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE6Pow22_sound fuel hq1 hnext e6 (by omega) hlim hab hdef_prev hm3 hm5

lemma checkW5_E1_sound {w5 s5 p5 p6 : ℕ} (hp6 : p6.Prime) (hp56 : p5 < p6) (hp6_7 : 7 < p6)
    (hs5_22 : 22 < s5) (hdef5 : s5 < 2 * w5) (hlim : w5 * p6 < LIMIT)
    (hm3 : (p6 + 1) % 3 ≠ 0) (hm5 : (p6 + 1) % 5 ≠ 0)
    (hchk : checkW5_E1 w5 s5 p5 = true) :
    s5 * (p6 + 1) - 2 * (w5 * p6) ≠ 2 ∧ s5 * (p6 + 1) - 2 * (w5 * p6) ≠ 22 := by
  simp only [checkW5_E1] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  have hns := prime_not_dvd_small hp6 hp6_7
  have hp6_m3 : p6 % 3 = 1 := by omega
  have hp6_m5 : p6 % 5 ≠ 4 := by omega
  have hbad_q : (Nat.ble p6 p5 || Nat.ble LIMIT (w5 * p6) || Nat.beq (p6 % 2) 0 ||
      !Nat.beq (p6 % 3) 1 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 5) 4 || Nat.beq (p6 % 7) 0) = false := by
    simp [ble_false hp56, ble_false hlim, beq_false hns.1, hp6_m3, beq_false hns.2.2.1,
      beq_false hp6_m5, beq_false hns.2.2.2]
  have hcheck_E : ∀ E, 0 < E → E < s5 → s5 * (p6 + 1) - 2 * (w5 * p6) = E →
      (s5 - E) % d5 = 0 ∧ (s5 - E) / d5 = p6 := by
    intro E hEpos hEs hE
    have hmul : d5 * p6 = s5 - E := by
      have : s5 + d5 = 2 * w5 := by omega
      have h1 : 2 * (w5 * p6) = s5 * p6 + d5 * p6 := by
        calc 2 * (w5 * p6) = (2 * w5) * p6 := by ring
          _ = (s5 + d5) * p6 := by rw [this]
          _ = s5 * p6 + d5 * p6 := by ring
      have h2 : s5 * (p6 + 1) = s5 * p6 + s5 := by ring
      omega
    refine ⟨by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p6 d5, ?_⟩
    rw [← hmul, Nat.mul_div_right p6 hd5_pos]
  constructor
  · intro hE2
    obtain ⟨hmod, hdiv⟩ := hcheck_E 2 (by decide) (by omega) hE2
    have h1 := hchk.1
    have hc : (Nat.ble s5 2 || !Nat.beq ((s5 - 2) % d5) 0) = false := by
      simp [ble_false (by omega : 2 < s5), hmod]
    rw [hc] at h1; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at h1
    rw [hbad_q] at h1; exact Bool.false_ne_true h1
  · intro hE22
    obtain ⟨hmod, hdiv⟩ := hcheck_E 22 (by decide) hs5_22 hE22
    have h2 := hchk.2
    have hc : (Nat.ble s5 22 || !Nat.beq ((s5 - 22) % d5) 0) = false := by
      simp [ble_false hs5_22, hmod]
    rw [hc] at h2; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at h2
    rw [hbad_q] at h2; exact Bool.false_ne_true h2

lemma checkW5_E2_sound {w5 s5 p5 p6 e6 : ℕ} (hp6 : p6.Prime) (hp56 : p5 < p6) (he6 : 2 ≤ e6)
    (hdef5 : s5 < 2 * w5) (hlim : w5 * p6 ^ e6 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6) < s5 * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 → s5 * powSum p6 j < 2 * (w5 * p6 ^ j))
    (hm3 : powSum p6 e6 % 3 ≠ 0) (hm5 : powSum p6 e6 % 5 ≠ 0)
    (hchk : checkW5_E2 w5 s5 p5 = true) :
    s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) ≠ 2 ∧ s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) ≠ 22 := by
  simp only [checkW5_E2] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  have huq : d5 * p6 < 2 * w5 ∧ 2 * w5 < d5 * (p6 + 1) :=
    unique_q_bounds hp6 he6 hdef5 hab (hdef_prev (e6 - 1) (by omega))
  obtain ⟨hmod_ne, hp6_eq⟩ := unique_q_eq hd5_pos huq.1 huq.2
  have hlim2 : w5 * p6 * p6 < LIMIT := by
    have h1 : p6 * p6 ≤ p6 ^ e6 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp6.pos he6
    have h2 := Nat.mul_le_mul_left w5 h1
    linarith only [h2, hlim, show w5 * p6 * p6 = w5 * (p6 * p6) by ring]
  have hlim_p5 : w5 * p5 * p5 < LIMIT := by
    have h1 : p5 * p5 ≤ p6 * p6 := Nat.mul_le_mul (le_of_lt hp56) (le_of_lt hp56)
    have h2 := Nat.mul_le_mul_left w5 h1
    linarith only [h2, hlim2, show w5 * p5 * p5 = w5 * (p5 * p5) by ring, show w5 * p6 * p6 = w5 * (p6 * p6) by ring]
  have hf1 : (Nat.ble LIMIT (w5 * p5 * p5) || Nat.beq ((2 * w5) % d5) 0) = false := by
    simp [ble_false hlim_p5, beq_false hmod_ne]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [← hp6_eq] at hchk
  have hf2 : (Nat.ble p6 p5 || Nat.ble LIMIT (w5 * p6 * p6)) = false := by
    simp [ble_false hp56, ble_false hlim2]
  rw [hf2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkE6Pow22 w5 s5 p6 10 (p6 ^ 2) (powSum p6 2) = true := by
    have h1 : p6 ^ 2 = p6 * p6 := by ring
    have h2 : powSum p6 2 = p6 * p6 + p6 + 1 := by simp [powSum]; ring
    rw [h1, h2]; exact hchk
  exact checkE6Pow22_sound 10 hp6.pos hstart e6 he6 hlim hab hdef_prev hm3 hm5

lemma checkE22_P5A_sound : ∀ (fuel : ℕ) {w4 s4 lo5 ub5 base : ℕ},
    base % 210 = 0 → checkE22_P5A w4 s4 lo5 ub5 fuel base = true →
    ∀ p5, base ≤ p5 → lo5 ≤ p5 → p5 ≤ ub5 → p5 % 210 ∈ MOD210_E1 →
    p5 % 11 ≠ 0 → p5 % 13 ≠ 0 →
    w4 * p5 * (p5 + 2) < LIMIT → s4 * (p5 + 1) < 2 * (w4 * p5) →
    (s4 * (p5 + 1)) % 5 ≠ 2 →
    (w4 * p5) * (s4 * (p5 + 1) - 22) < LIMIT * (2 * (w4 * p5) - s4 * (p5 + 1)) →
    checkW5_E1 (w4 * p5) (s4 * (p5 + 1)) p5 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkE22_P5A] at h
  | fuel + 1, w4, s4, lo5, ub5, base, hdiv, h, p5, hbp, hlo, hub, hmem, h11, h13, hlim, hdef, hm5, hq => by
    simp only [checkE22_P5A] at h
    have hlim_b : w4 * base * (base + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hbp) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w4 * base * (base + 2)) || Nat.blt ub5 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub5)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p5 < base + 210
    · have hp5_eq : base + p5 % 210 = p5 := by omega
      have hr := h.1 (p5 % 210) hmem
      rw [hp5_eq] at hr
      have h2 : (Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
          Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
          Nat.ble LIMIT (w4 * p5 * (p5 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have h3 : (Nat.ble (2 * (w4 * p5)) (s4 * (p5 + 1)) || Nat.beq ((s4 * (p5 + 1)) % 5) 2) = false := by
        simp [ble_false hdef, beq_false hm5]
      rw [h3] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      rw [ble_false hq] at hr; simpa using hr
    · exact checkE22_P5A_sound fuel (by omega) h.2 p5 (by omega) hlo hub hmem h11 h13 hlim hdef hm5 hq

lemma checkE22_P5B_sound : ∀ (fuel : ℕ) {w4 s4 lo5 ub5 base : ℕ},
    base % 210 = 0 → checkE22_P5B w4 s4 lo5 ub5 fuel base = true →
    ∀ p5, base ≤ p5 → lo5 ≤ p5 → p5 ≤ ub5 → p5 % 210 ∈ MOD210_E1 →
    p5 % 11 ≠ 0 → p5 % 13 ≠ 0 →
    w4 * p5 * (p5 + 2) * (p5 + 2) < LIMIT →
    checkW5_E2 (w4 * p5) (s4 * (p5 + 1)) p5 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [checkE22_P5B] at h
  | fuel + 1, w4, s4, lo5, ub5, base, hdiv, h, p5, hbp, hlo, hub, hmem, h11, h13, hlim => by
    simp only [checkE22_P5B] at h
    have hlim_b : w4 * base * (base + 2) * (base + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hbp) (by omega)) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w4 * base * (base + 2) * (base + 2)) || Nat.blt ub5 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub5)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p5 < base + 210
    · have hp5_eq : base + p5 % 210 = p5 := by omega
      have hr := h.1 (p5 % 210) hmem
      rw [hp5_eq] at hr
      have h2 : (Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
          Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
          Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, ble_false hlim]
      rw [h2] at hr; simpa using hr
    · exact checkE22_P5B_sound fuel (by omega) h.2 p5 (by omega) hlo hub hmem h11 h13 hlim

lemma checkE22_P5CPow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkE22_P5CPow w4 s4 p5 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5', k ≤ e5' → w4 * p5 ^ e5' * (p5 + 2) < LIMIT →
    powSum p5 e5' % 3 ≠ 0 → powSum p5 e5' % 5 ≠ 0 →
    s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5') →
    (w4 * p5 ^ e5') * (s4 * powSum p5 e5' - 22) <
      LIMIT * (2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') →
    checkW5_E1 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true ∧
    checkW5_E2 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE22_P5CPow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, e5', hke, hlim, hm3, hm5, hdef, hq => by
    simp only [checkE22_P5CPow] at h
    have hlim_k : w4 * p5 ^ k * (p5 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5' = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p5 e5' % 3) 0 || Nat.beq (powSum p5 e5' % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hq] at h1; simpa only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] using h1
    · have hnext : checkE22_P5CPow w4 s4 p5 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE22_P5CPow_sound fuel hp5 hnext e5' (by omega) hlim hm3 hm5 hdef hq

lemma checkE22_P5C_sound : ∀ (fuel : ℕ) {w4 s4 lo5 ub5 base : ℕ},
    base % 210 = 0 → checkE22_P5C w4 s4 lo5 ub5 fuel base = true →
    ∀ p5, base ≤ p5 → lo5 ≤ p5 → p5 ≤ ub5 → p5 % 210 ∈ MOD210_COP →
    p5 % 11 ≠ 0 → p5 % 13 ≠ 0 →
    w4 * p5 * p5 * (p5 + 2) < LIMIT →
    checkE22_P5CPow w4 s4 p5 12 (p5 ^ 2) (powSum p5 2) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [checkE22_P5C] at h
  | fuel + 1, w4, s4, lo5, ub5, base, hdiv, h, p5, hbp, hlo, hub, hmem, h11, h13, hlim => by
    simp only [checkE22_P5C] at h
    have hlim_b : w4 * base * base * (base + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hbp) hbp) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w4 * base * base * (base + 2)) || Nat.blt ub5 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub5)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p5 < base + 210
    · have hp5_eq : base + p5 % 210 = p5 := by omega
      have hr := h.1 (p5 % 210) hmem
      rw [hp5_eq] at hr
      have h2 : (Nat.blt p5 lo5 || Nat.blt ub5 p5 ||
          Nat.beq (p5 % 11) 0 || Nat.beq (p5 % 13) 0 ||
          Nat.ble LIMIT (w4 * p5 * p5 * (p5 + 2))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, ble_false hlim]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have ha : p5 ^ 2 = p5 * p5 := by ring
      have hb : powSum p5 2 = p5 * p5 + p5 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact hr
    · exact checkE22_P5C_sound fuel (by omega) h.2 p5 (by omega) hlo hub hmem h11 h13 hlim

lemma quad_disc_pos {A B C x : ℕ} (hx : A * x * x + C < B * x) : 4 * A * C < B * B := by
  by_cases hA : A = 0
  · subst hA; simp at hx ⊢
    by_cases hB : B = 0
    · subst hB; simp at hx
    · exact hB
  · have h1 : 4 * A * (A * x * x + C) < 4 * A * (B * x) := Nat.mul_lt_mul_of_pos_left hx (by omega)
    have h2 : 4 * A * (B * x) ≤ (2 * A * x) * (2 * A * x) + B * B := by
      zify; nlinarith [sq_nonneg ((2 * (A : ℤ) * x) - B)]
    nlinarith

lemma checkE22_W4_caseA {w4 s4 p4 p5 p6 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp56 : p5 < p6) (hp5_19 : 19 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hs4_22 : 22 < s4) (h5w4 : 5 ∣ w4)
    (hdef4 : s4 < 2 * w4) (hdef5 : s4 * (p5 + 1) < 2 * (w4 * p5))
    (hlim : w4 * p5 * p6 < LIMIT)
    (hab : 2 * (w4 * p5 * p6) < s4 * (p5 + 1) * (p6 + 1))
    (hm3_6 : (p6 + 1) % 3 ≠ 0) (hm5_6 : (p6 + 1) % 5 ≠ 0)
    (hp5_11 : p5 % 11 ≠ 0) (hp5_13 : p5 % 13 ≠ 0)
    (hmem5_e1 : p5 % 210 ∈ MOD210_E1)
    (hb0_le : max (p4 + 2) (s4 / (2 * w4 - s4) + 1) / 210 * 210 ≤ p5)
    (hlo5 : max (p4 + 2) (s4 / (2 * w4 - s4) + 1) ≤ p5)
    (hp5_ub : p5 ≤ 2 * s4 / (2 * w4 - s4) + 1)
    (hqw5 : (w4 * p5) * (s4 * (p5 + 1) - 22) < LIMIT * (2 * (w4 * p5) - s4 * (p5 + 1)))
    (hE_or : s4 * (p5 + 1) * (p6 + 1) - 2 * (w4 * p5 * p6) = 2 ∨
      s4 * (p5 + 1) * (p6 + 1) - 2 * (w4 * p5 * p6) = 22)
    (hokA : (if Nat.ble (LIMIT * (2 * w4 - s4)) (w4 * (s4 - 22)) then true
      else
        let B := LIMIT * (2 * w4 - s4) - w4 * (s4 - 22)
        if Nat.ble (B * B) (4 * (w4 * s4) * (LIMIT * s4)) then true
        else checkE22_P5A w4 s4 (max (p4 + 2) (s4 / (2 * w4 - s4) + 1)) (2 * s4 / (2 * w4 - s4) + 1) 100
          ((max (p4 + 2) (s4 / (2 * w4 - s4) + 1) / 210) * 210)) = true) : False := by
  set d4 := 2 * w4 - s4
  have hns6 := prime_not_dvd_small hp6 (by omega)
  have hE_mod5 : (s4 * (p5 + 1) * (p6 + 1)) % 5 = 2 := by
    have h5n : 5 ∣ 2 * (w4 * p5 * p6) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5w4 _) _) 2
    have heq : s4 * (p5 + 1) * (p6 + 1) =
        (s4 * (p5 + 1) * (p6 + 1) - 2 * (w4 * p5 * p6)) + 2 * (w4 * p5 * p6) := by omega
    rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd h5n, add_zero, Nat.mod_mod]
    rcases hE_or with h | h <;> rw [h]
  have hs5_mod5 : (s4 * (p5 + 1)) % 5 ≠ 2 := by
    intro h2
    rw [Nat.mul_mod, h2] at hE_mod5
    have h1 : (p6 + 1) % 5 = 1 := by omega
    have : p6 % 5 = 0 := by omega
    exact hns6.2.2.1 this
  have hd5_eq : 2 * (w4 * p5) - s4 * (p5 + 1) = d4 * p5 - s4 := by
    have : 2 * w4 = s4 + d4 := by omega
    have h1 : 2 * (w4 * p5) = s4 * p5 + d4 * p5 := by
      calc 2 * (w4 * p5) = (2 * w4) * p5 := by ring
        _ = (s4 + d4) * p5 := by rw [this]
        _ = s4 * p5 + d4 * p5 := by ring
    have h2 : s4 * (p5 + 1) = s4 * p5 + s4 := by ring
    omega
  have hs5_sub : s4 * (p5 + 1) - 22 = s4 * p5 + (s4 - 22) := by
    have : s4 * (p5 + 1) = s4 * p5 + s4 := by ring
    omega
  have hle_s4 : s4 ≤ d4 * p5 := by
    have h1 : s4 * powSum p5 1 < 2 * (w4 * p5 ^ 1) := by simpa [powSum, pow_one] using hdef5
    exact le_of_lt (deficient_lower_p hp5.pos (by decide) hdef4 h1)
  have hquad_raw : (w4 * s4) * p5 * p5 + LIMIT * s4 + w4 * (s4 - 22) * p5 < LIMIT * d4 * p5 := by
    rw [hd5_eq, hs5_sub] at hqw5
    have h1 : LIMIT * (d4 * p5 - s4) + LIMIT * s4 = LIMIT * d4 * p5 := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left LIMIT hle_s4)]; ring
    have h2 : (w4 * p5) * (s4 * p5 + (s4 - 22)) = (w4 * s4) * p5 * p5 + w4 * (s4 - 22) * p5 := by ring
    omega
  have hB_pos : w4 * (s4 - 22) < LIMIT * d4 := by
    have : (w4 * (s4 - 22)) * p5 < (LIMIT * d4) * p5 := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  set B := LIMIT * d4 - w4 * (s4 - 22)
  have hquad_B : (w4 * s4) * p5 * p5 + LIMIT * s4 < B * p5 := by
    have h1 : B * p5 + w4 * (s4 - 22) * p5 = LIMIT * d4 * p5 := by
      dsimp [B]; rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right p5 (le_of_lt hB_pos))]
    omega
  have hdisc : 4 * (w4 * s4) * (LIMIT * s4) < B * B := quad_disc_pos hquad_B
  rw [ble_false hB_pos] at hokA; simp only [Bool.false_eq_true, ↓reduceIte] at hokA
  rw [ble_false hdisc] at hokA; simp only [Bool.false_eq_true, ↓reduceIte] at hokA
  have hlim_5 : w4 * p5 * (p5 + 2) < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left _ h56) hlim
  have hw5_chk := checkE22_P5A_sound 100 (by omega) hokA p5 hb0_le hlo5 hp5_ub hmem5_e1
    hp5_11 hp5_13 hlim_5 hdef5 hs5_mod5 hqw5
  have hs5_22 : 22 < s4 * (p5 + 1) := lt_of_lt_of_le hs4_22 (Nat.le_mul_of_pos_right s4 (by omega))
  have hres := checkW5_E1_sound hp6 hp56 (by omega) hs5_22 hdef5 hlim hm3_6 hm5_6 hw5_chk
  rcases hE_or with h2 | h22
  · exact hres.1 h2
  · exact hres.2 h22

lemma checkE22_W4_sound {w4 s4 p4 p5 e5' p6 e6 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp42 : p4 + 2 ≤ p5) (hp56 : p5 < p6) (hp5_19 : 19 ≤ p5)
    (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hs4_22 : 22 < s4) (h5w4 : 5 ∣ w4)
    (hdef4 : s4 < 2 * w4) (hdef5 : s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5'))
    (hlim : w4 * p5 ^ e5' * p6 ^ e6 < LIMIT)
    (hab : 2 * (w4 * p5 ^ e5' * p6 ^ e6) < s4 * powSum p5 e5' * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 → s4 * powSum p5 e5' * powSum p6 j < 2 * (w4 * p5 ^ e5' * p6 ^ j))
    (hm3_5 : powSum p5 e5' % 3 ≠ 0) (hm5_5 : powSum p5 e5' % 5 ≠ 0)
    (hm3_6 : powSum p6 e6 % 3 ≠ 0) (hm5_6 : powSum p6 e6 % 5 ≠ 0)
    (hchk : checkE22_W4 w4 s4 p4 = true) :
    s4 * powSum p5 e5' * powSum p6 e6 - 2 * (w4 * p5 ^ e5' * p6 ^ e6) ≠ 2 ∧
    s4 * powSum p5 e5' * powSum p6 e6 - 2 * (w4 * p5 ^ e5' * p6 ^ e6) ≠ 22 := by
  simp only [checkE22_W4] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨hokA, hokB⟩, hokC⟩ := hchk
  set d4 := 2 * w4 - s4
  have hd4_pos : 0 < d4 := by omega
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h56 : p5 + 2 ≤ p6 := by omega
  have hp5_low : s4 / d4 + 1 ≤ p5 := div_add_one_le_of_lt hd4_pos (deficient_lower_p hp5.pos he5' hdef4 hdef5)
  have hab2 := ab_tail2 hp5.one_lt hp6.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2) le_rfl h56 hab
  have htail2 := d_bound_tail2 hdef4 (by omega) hab2
  have hp5_ub : p5 ≤ 2 * s4 / d4 + 1 := le_div_add_one_of_mul_lt hd4_pos htail2
  have hlo5 : max (p4 + 2) (s4 / d4 + 1) ≤ p5 := max_le hp42 hp5_low
  have hb0_le : max (p4 + 2) (s4 / d4 + 1) / 210 * 210 ≤ p5 := le_trans (Nat.div_mul_le_self _ 210) hlo5
  have hns5 := prime_not_dvd_small hp5 (by omega)
  have hp5_11 : p5 % 11 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hp5_13 : p5 % 13 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  set w5 := w4 * p5 ^ e5'
  set s5 := s4 * powSum p5 e5'
  set d5 := 2 * w5 - s5
  have hs5_22 : 22 < s5 := lt_of_lt_of_le hs4_22 (Nat.le_mul_of_pos_right s4 (powSum_pos p5 e5'))
  have hquad_w5 : s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) ≤ 22 → w5 * (s5 - 22) < LIMIT * d5 := by
    intro hE_le
    have hp6_d5 : s5 - 22 ≤ d5 * p6 := by
      by_cases he6_1 : e6 = 1
      · subst he6_1
        have hps1 : powSum p6 1 = p6 + 1 := by simp [powSum]
        rw [hps1, pow_one] at hE_le hab
        have : s5 + d5 = 2 * w5 := by omega
        have h1 : 2 * (w5 * p6) = s5 * p6 + d5 * p6 := by
          calc 2 * (w5 * p6) = (2 * w5) * p6 := by ring
            _ = (s5 + d5) * p6 := by rw [this]
            _ = s5 * p6 + d5 * p6 := by ring
        have h2 : s5 * (p6 + 1) = s5 * p6 + s5 := by ring
        omega
      · have hprev1 := hdef_prev 1 (by omega)
        have hps1 : powSum p6 1 = p6 + 1 := by simp [powSum]
        rw [hps1, pow_one] at hprev1
        have : s5 + d5 = 2 * w5 := by omega
        have h1 : 2 * (w5 * p6) = s5 * p6 + d5 * p6 := by
          calc 2 * (w5 * p6) = (2 * w5) * p6 := by ring
            _ = (s5 + d5) * p6 := by rw [this]
            _ = s5 * p6 + d5 * p6 := by ring
        have h2 : s5 * (p6 + 1) = s5 * p6 + s5 := by ring
        omega
    have hw5p6 : w5 * p6 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.le_self_pow (by omega) p6)) hlim
    have hd5_pos : 0 < d5 := by omega
    calc w5 * (s5 - 22) ≤ w5 * (d5 * p6) := Nat.mul_le_mul_left w5 hp6_d5
      _ = (w5 * p6) * d5 := by ring
      _ < LIMIT * d5 := Nat.mul_lt_mul_of_pos_right hw5p6 hd5_pos
  by_contra hbad
  have hE_or : s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) = 2 ∨
      s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) = 22 := by tauto
  have hE_le22 : s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) ≤ 22 := by rcases hE_or with h | h <;> omega
  have hqw5 := hquad_w5 hE_le22
  by_cases he5_1 : e5' = 1
  · subst he5_1
    have hps5 : powSum p5 1 = p5 + 1 := by simp [powSum]
    have hp5_m3 : p5 % 3 = 1 := by rw [hps5] at hm3_5; omega
    have hp5_m5 : p5 % 5 ≠ 4 := by rw [hps5] at hm5_5; omega
    have hmem5_e1 : p5 % 210 ∈ MOD210_E1 := mod210_e1_mem (Nat.mod_lt p5 (by decide))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases he6_1 : e6 = 1
    · subst he6_1
      have hps6 : powSum p6 1 = p6 + 1 := by simp [powSum]
      have hdef5' : s4 * (p5 + 1) < 2 * (w4 * p5) := by
        dsimp only [w5, s5] at hdef5; rwa [hps5, pow_one] at hdef5
      have hlim' : w4 * p5 * p6 < LIMIT := by
        dsimp only [w5] at hlim; simpa [pow_one] using hlim
      have hab' : 2 * (w4 * p5 * p6) < s4 * (p5 + 1) * (p6 + 1) := by
        dsimp only [w5, s5] at hab; rwa [hps5, hps6, pow_one, pow_one] at hab
      have hqw5' : (w4 * p5) * (s4 * (p5 + 1) - 22) < LIMIT * (2 * (w4 * p5) - s4 * (p5 + 1)) := by
        dsimp only [w5, s5, d5] at hqw5; rwa [pow_one, hps5] at hqw5
      have hE_or' : s4 * (p5 + 1) * (p6 + 1) - 2 * (w4 * p5 * p6) = 2 ∨
          s4 * (p5 + 1) * (p6 + 1) - 2 * (w4 * p5 * p6) = 22 := by
        dsimp only [w5, s5] at hE_or; rwa [hps5, hps6, pow_one, pow_one] at hE_or
      exact checkE22_W4_caseA hp5 hp6 hp56 hp5_19 h56 hs4_22 h5w4 hdef4 hdef5' hlim' hab'
        (by rwa [hps6] at hm3_6) (by rwa [hps6] at hm5_6)
        hp5_11 hp5_13 hmem5_e1 hb0_le hlo5 hp5_ub hqw5' hE_or' hokA
    · have he6_2 : 2 ≤ e6 := by omega
      have hlim_1 : w4 * p5 * p6 ^ e6 < LIMIT := by
        dsimp only [w5] at hlim; rwa [pow_one] at hlim
      have hlim_b : w4 * p5 * (p5 + 2) * (p5 + 2) < LIMIT := by
        have h1 : (p5 + 2) * (p5 + 2) ≤ p6 ^ e6 :=
          le_trans (Nat.mul_le_mul h56 h56) (by rw [← pow_two]; exact Nat.pow_le_pow_right hp6.pos he6_2)
        have h2 : w4 * p5 * ((p5 + 2) * (p5 + 2)) < LIMIT :=
          lt_of_le_of_lt (Nat.mul_le_mul_left (w4 * p5) h1) hlim_1
        linarith only [h2, show w4 * p5 * (p5 + 2) * (p5 + 2) = w4 * p5 * ((p5 + 2) * (p5 + 2)) by ring]
      have hw5_chk := checkE22_P5B_sound 40 (by omega) hokB p5 hb0_le hlo5 hp5_ub hmem5_e1
        hp5_11 hp5_13 hlim_b
      have hdef5' : s4 * (p5 + 1) < 2 * (w4 * p5) := by
        dsimp only [w5, s5] at hdef5; rwa [hps5, pow_one] at hdef5
      have hab' : 2 * (w4 * p5 * p6 ^ e6) < s4 * (p5 + 1) * powSum p6 e6 := by
        dsimp only [w5, s5] at hab; rwa [hps5, pow_one] at hab
      have hres := checkW5_E2_sound hp6 hp56 he6_2 hdef5' hlim_1 hab'
        (fun j hj => by have := hdef_prev j hj; dsimp only [w5, s5] at this; rwa [hps5, pow_one] at this)
        hm3_6 hm5_6 hw5_chk
      have hbad' : ¬ (s4 * (p5 + 1) * powSum p6 e6 - 2 * (w4 * p5 * p6 ^ e6) ≠ 2 ∧
          s4 * (p5 + 1) * powSum p6 e6 - 2 * (w4 * p5 * p6 ^ e6) ≠ 22) := by
        dsimp only [s5, w5] at hbad; rwa [hps5, pow_one] at hbad
      exact hbad' hres
  · have he5_2 : 2 ≤ e5' := by omega
    have hmem5_cop : p5 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp5 (by omega)
    have hlim_5 : w4 * p5 ^ e5' * (p5 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans h56 (Nat.le_self_pow (by omega) p6))) hlim
    have hlim_c : w4 * p5 * p5 * (p5 + 2) < LIMIT := by
      have h1 : p5 * p5 ≤ p5 ^ e5' := by rw [← pow_two]; exact Nat.pow_le_pow_right hp5.pos he5_2
      have h2 := Nat.mul_le_mul_right (p5 + 2) (Nat.mul_le_mul_left w4 h1)
      linarith only [h2, hlim_5, show w4 * p5 * p5 * (p5 + 2) = w4 * (p5 * p5) * (p5 + 2) by ring]
    have hp5pow := checkE22_P5C_sound 40 (by omega) hokC p5 hb0_le hlo5 hp5_ub hmem5_cop
      hp5_11 hp5_13 hlim_c
    obtain ⟨hw5_e1, hw5_e2⟩ := checkE22_P5CPow_sound 12 hp5.pos hp5pow e5' he5_2 hlim_5 hm3_5 hm5_5 hdef5 hqw5
    by_cases he6_1 : e6 = 1
    · subst he6_1
      have hps6 : powSum p6 1 = p6 + 1 := by simp [powSum]
      have hres := checkW5_E1_sound hp6 hp56 (by omega) hs5_22 hdef5
        (by simpa [pow_one] using hlim) (by rwa [hps6] at hm3_6) (by rwa [hps6] at hm5_6) hw5_e1
      have hbad' : ¬ (s5 * (p6 + 1) - 2 * (w5 * p6) ≠ 2 ∧ s5 * (p6 + 1) - 2 * (w5 * p6) ≠ 22) := by
        rwa [hps6, pow_one] at hbad
      exact hbad' hres
    · exact hbad (checkW5_E2_sound hp6 hp56 (by omega) hdef5 hlim hab hdef_prev hm3_6 hm5_6 hw5_e2)

lemma checkE22_P4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkE22_P4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT →
    powSum p4 e4 % 3 ≠ 0 → powSum p4 e4 % 5 ≠ 0 →
    checkE22_W4 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE22_P4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hm3, hm5 => by
    simp only [checkE22_P4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) * (p4 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p4 e4 % 3) 0 || Nat.beq (powSum p4 e4 % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simpa using h1
    · have hnext : checkE22_P4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE22_P4Pow_sound fuel hp4 hnext e4 (by omega) hlim hm3 hm5

lemma checkE22_P4Loop_sound : ∀ (fuel : ℕ) {w3 s3 lo4 ub4 base : ℕ},
    base % 210 = 0 → checkE22_P4Loop w3 s3 lo4 ub4 fuel base = true →
    ∀ p4, base ≤ p4 → lo4 ≤ p4 → p4 ≤ ub4 → p4 % 210 ∈ MOD210_COP →
    p4 % 11 ≠ 0 → p4 % 13 ≠ 0 → s3 % p4 ≠ 0 →
    w3 * p4 * (p4 + 2) * (p4 + 4) < LIMIT →
    2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3) < s3 * p4 * (p4 + 2) * (p4 + 4) →
    checkE22_P4Pow w3 s3 p4 12 (p4 ^ 1) (powSum p4 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [checkE22_P4Loop] at h
  | fuel + 1, w3, s3, lo4, ub4, base, hdiv, h, p4, hbp, hlo, hub, hmem, h11, h13, hndvd, hlim, hab3 => by
    simp only [checkE22_P4Loop] at h
    have hlim_b : w3 * base * (base + 2) * (base + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w3 hbp) (by omega)) (by omega)) hlim
    have h1 : (Nat.ble LIMIT (w3 * base * (base + 2) * (base + 4)) || Nat.blt ub4 base) = false := by
      simp [ble_false hlim_b, blt_false (by omega : base ≤ ub4)]
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hlt : p4 < base + 210
    · have hp4_eq : base + p4 % 210 = p4 := by omega
      have hr := h.1 (p4 % 210) hmem
      rw [hp4_eq] at hr
      have h2 : (Nat.blt p4 lo4 || Nat.blt ub4 p4 ||
          Nat.beq (p4 % 11) 0 || Nat.beq (p4 % 13) 0 || Nat.beq (s3 % p4) 0 ||
          Nat.ble LIMIT (w3 * p4 * (p4 + 2) * (p4 + 4)) ||
          Nat.ble (s3 * p4 * (p4 + 2) * (p4 + 4)) (2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3))) = false := by
        simp [blt_false hlo, blt_false hub, beq_false h11, beq_false h13, beq_false hndvd, ble_false hlim, ble_false hab3]
      rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      simpa [powSum] using hr
    · exact checkE22_P4Loop_sound fuel (by omega) h.2 p4 (by omega) hlo hub hmem h11 h13 hndvd hlim hab3

lemma checkE22_P3Pow_sound : ∀ (fuel : ℕ) {w2 s2 p3 k : ℕ},
    1 ≤ p3 → checkE22_P3Pow w2 s2 p3 fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3', k ≤ e3' → w2 * p3 ^ e3' * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT →
    powSum p3 e3' % 3 ≠ 0 → powSum p3 e3' % 5 ≠ 0 →
    checkE22_W3 (w2 * p3 ^ e3') (s2 * powSum p3 e3') p3 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE22_P3Pow] at h
  | fuel + 1, w2, s2, p3, k, hp3, h, e3', hke, hlim, hm3, hm5 => by
    simp only [checkE22_P3Pow] at h
    have hlim_k : w2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 hke))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3' = k
    · subst heq
      have h1 := h.1
      have hf : (Nat.beq (powSum p3 e3' % 3) 0 || Nat.beq (powSum p3 e3' % 5) 0) = false := by
        simp [beq_false hm3, beq_false hm5]
      rw [hf] at h1; simpa using h1
    · have hnext : checkE22_P3Pow w2 s2 p3 fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE22_P3Pow_sound fuel hp3 hnext e3' (by omega) hlim hm3 hm5

lemma ok_w6h2_e22_p3 {p3 : ℕ} (hp3_mem : p3 ∈ P3_NO13) : checkE22_P3All p3 = true := by
  simp only [P3_NO13, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
  rcases hp3_mem with rfl | hge17
  · exact ok_w6h2_e22_11
  · have hm : p3 ∈ P3_GE17 := by
      rcases hge17 with rfl|rfl|rfl|rfl|rfl <;> decide
    exact List.all_eq_true.mp ok_w6h2_e22_ge17 p3 hm

lemma w6h2_e22_not_2_22 {e5 p3 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (he5_lo : 2 ≤ e5) (he5_hi : e5 ≤ 22)
    (hp3_mem : p3 ∈ P3_LIST) (hp3_le : p3 ≤ p3Max e5)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hlim : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIMIT)
    (hdef3 : 13 * powSum 5 e5 * powSum p3 e3' < 2 * (9 * 5 ^ e5 * p3 ^ e3'))
    (hdef4 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4))
    (hdef5 : 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5'))
    (hab : 2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) <
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6)
    (hdef_prev : ∀ j, j < e6 →
      13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 j <
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ j)) :
    13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 2 ∧
    13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 -
      2 * (9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) ≠ 22 := by
  set n := 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6
  set sn := 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 * powSum p5 e5' * powSum p6 e6
  by_contra hbad
  have hE_or : sn - 2 * n = 2 ∨ sn - 2 * n = 22 := by tauto
  have hnot3 : ¬ 3 ∣ sn := by
    intro h3
    have h3n : 3 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _
    have h3E : 3 ∣ (sn - 2 * n) := Nat.dvd_sub h3 (dvd_mul_of_dvd_right h3n 2)
    rcases hE_or with h | h <;> rw [h] at h3E <;> norm_num at h3E
  have hnot5 : ¬ 5 ∣ sn := by
    intro h5
    have h5n : 5 ∣ n := by
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _
    have h5E : 5 ∣ (sn - 2 * n) := Nat.dvd_sub h5 (dvd_mul_of_dvd_right h5n 2)
    rcases hE_or with h | h <;> rw [h] at h5E <;> norm_num at h5E
  have h13_sn : 13 ∣ sn := by
    dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right 13 _) _) _) _) _
  have hnot13_n : ¬ 13 ∣ n := by
    intro h13
    have h13E : 13 ∣ (sn - 2 * n) := Nat.dvd_sub h13_sn (dvd_mul_of_dvd_right h13 2)
    rcases hE_or with h | h <;> rw [h] at h13E <;> norm_num at h13E
  have hp3_ne13 : p3 ≠ 13 := by
    intro h13; apply hnot13_n; dsimp [n]; rw [h13]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _) _
  have hp4_ne13 : p4 ≠ 13 := by
    intro h13; apply hnot13_n; dsimp [n]; rw [h13]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _
  have hp3_no13 : p3 ∈ P3_NO13 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (exfalso; exact hp3_ne13 rfl) | decide
  have hp3_11 : 11 ≤ p3 := by
    simp only [P3_LIST, List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
    rcases hp3_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hnot_dvd_ge17 : ∀ q : ℕ, q.Prime → 17 ≤ q → q ∣ n → ¬ q ∣ sn := by
    intro q hqp hq17 hqn hqsn
    have hqE : q ∣ (sn - 2 * n) := Nat.dvd_sub hqsn (dvd_mul_of_dvd_right hqn 2)
    rcases hE_or with h | h
    · rw [h] at hqE; have := Nat.le_of_dvd (by decide) hqE; omega
    · rw [h] at hqE
      have hle : q ≤ 22 := Nat.le_of_dvd (by decide) hqE
      interval_cases q <;> first | exact absurd hqp (by decide) | norm_num at hqE
  have h3_e5 : powSum 5 e5 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _) _)
  have he5_mem : e5 ∈ E5_EVEN := by
    interval_cases e5 <;> first | decide | (exfalso; exact h3_e5 (by decide))
  have hm3_3' : powSum p3 e3' % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have hm5_3' : powSum p3 e3' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
  have hm3_4 : powSum p4 e4 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have hm5_4 : powSum p4 e4 % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
  have hm3_5' : powSum p5 e5' % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hm5_5' : powSum p5 e5' % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hm3_6 : powSum p6 e6 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  have hm5_6 : powSum p6 e6 % 5 ≠ 0 := fun h0 => hnot5 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h34 : p3 + 2 ≤ p4 := by omega
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hq17 : 17 ≤ p4 := by
    by_contra hlt; have : p4 = 13 ∨ p4 = 15 := by omega
    rcases this with h | h
    · exact hp4_ne13 h
    · subst h; exact absurd hp4 (by decide)
  have hr19 : 19 ≤ p5 := by omega
  have hs23 : 23 ≤ p6 := by
    by_contra hlt; have : p6 = 21 := by omega
    subst this; exact absurd hp6 (by decide)
  have hp3_ge17_ndvd : 17 ≤ p3 → (13 * powSum 5 e5) % p3 ≠ 0 := by
    intro h17 h0
    apply hnot_dvd_ge17 p3 hp3 h17
    · dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self p3 (by omega)) _) _) _) _
    · dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _) _
  have hp4_ndvd : (13 * powSum 5 e5 * powSum p3 e3') % p4 ≠ 0 := by
    intro h0
    apply hnot_dvd_ge17 p4 hp4 hq17
    · dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self p4 (by omega)) _) _) _
    · dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _) _
  have hlim4 : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans h45 (Nat.le_self_pow (by omega) p5)))
      (le_trans (by omega) (Nat.le_self_pow (by omega) p6))) hlim
  have hlim4_1 : 9 * 5 ^ e5 * p3 ^ e3' * p4 * (p4 + 2) * (p4 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p4)))) hlim4
  have hlim3 : 9 * 5 ^ e5 * p3 ^ e3' * (p3 + 2) * (p3 + 4) * (p3 + 6) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (le_trans h34 (Nat.le_self_pow (by omega) p4))) (by omega)) (by omega)) hlim4
  have hlim2 : 9 * 5 ^ e5 * 11 * 17 * 19 * 23 < LIMIT := by
    have h1 : 9 * 5 ^ e5 * 11 * 17 * 19 * 23 ≤ 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans hp3_11 (Nat.le_self_pow (by omega) p3)))
        (le_trans hq17 (Nat.le_self_pow (by omega) p4)))
        (le_trans hr19 (Nat.le_self_pow (by omega) p5)))
        (le_trans hs23 (Nat.le_self_pow (by omega) p6))
    omega
  have hp3all := ok_w6h2_e22_p3 hp3_no13
  simp only [checkE22_P3All, List.all_eq_true] at hp3all
  have hc1 := hp3all e5 he5_mem
  have hf1 : (Nat.ble LIMIT (9 * 5 ^ e5 * 11 * 17 * 19 * 23) || Nat.blt (p3Max e5) p3) = false := by
    simp [ble_false hlim2, blt_false hp3_le]
  rw [hf1] at hc1; simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  have hf2 : (Nat.ble 17 p3 && Nat.beq ((13 * powSum 5 e5) % p3) 0) = false := by
    by_cases h17 : 17 ≤ p3
    · simp [beq_false (hp3_ge17_ndvd h17)]
    · simp [ble_false (by omega : p3 < 17)]
  rw [hf2] at hc1; simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  have hst3 : checkE22_P3Pow (9 * 5 ^ e5) (13 * powSum 5 e5) p3 18 (p3 ^ 1) (powSum p3 1) = true := by
    simpa [powSum] using hc1
  have hw3 := checkE22_P3Pow_sound 18 hp3.pos hst3 e3' he3' hlim3 hm3_3' hm5_3'
  simp only [checkE22_W3] at hw3
  rw [ble_false (by omega)] at hw3; simp only [Bool.false_eq_true, ↓reduceIte] at hw3
  set w3 := 9 * 5 ^ e5 * p3 ^ e3'
  set s3 := 13 * powSum 5 e5 * powSum p3 e3'
  set d3 := 2 * w3 - s3
  have hp4_low : s3 / d3 + 1 ≤ p4 := div_add_one_le_of_lt (by omega) (deficient_lower_p hp4.pos he4 hdef3 hdef4)
  have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
    (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab
  have htail3 := d_bound_tail3 hdef3 (by omega) hab3
  have hp4_ub : p4 ≤ 3 * s3 / d3 + 1 := le_div_add_one_of_mul_lt (by omega) htail3
  have hmem4 : p4 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp4 (by omega)
  have hp4_11 : p4 % 11 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp4).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hp4_13 : p4 % 13 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp4).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hlo4 : max (p3 + 2) (s3 / d3 + 1) ≤ p4 := max_le h34 hp4_low
  have hab3' : 2 * w3 * (p4 - 1) * (p4 + 1) * (p4 + 3) < s3 * p4 * (p4 + 2) * (p4 + 4) := by
    have ha : (p4 + 2) - 1 = p4 + 1 := by omega
    have hb : (p4 + 4) - 1 = p4 + 3 := by omega
    rw [ha, hb] at hab3
    simpa only [w3, s3] using hab3
  have hp4pow := checkE22_P4Loop_sound 8 (by omega) hw3 p4
    (le_trans (Nat.div_mul_le_self _ 210) hlo4) hlo4 hp4_ub hmem4 hp4_11 hp4_13 hp4_ndvd hlim4_1 hab3'
  have hw4 := checkE22_P4Pow_sound 12 hp4.pos hp4pow e4 he4 hlim4 hm3_4 hm5_4
  set w4 := w3 * p4 ^ e4
  set s4 := s3 * powSum p4 e4
  have hs4_22 : 22 < s4 := by
    have hps5 : 31 ≤ powSum 5 e5 := le_trans (by decide : 31 ≤ powSum 5 2) (powSum_mono_right (by decide) he5_lo)
    have h1 : 13 * 31 ≤ 13 * powSum 5 e5 := Nat.mul_le_mul_left 13 hps5
    have h2 : 13 * powSum 5 e5 ≤ s4 := by
      dsimp [s4, s3]
      calc 13 * powSum 5 e5
          ≤ 13 * powSum 5 e5 * powSum p3 e3' := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
        _ ≤ 13 * powSum 5 e5 * powSum p3 e3' * powSum p4 e4 := Nat.le_mul_of_pos_right _ (powSum_pos _ _)
    omega
  have h5w4 : 5 ∣ w4 := by
    dsimp [w4, w3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _
  exact hbad (checkE22_W4_sound hp5 hp6 h45 hp56 hr19 he5' he6 hs4_22 h5w4
    hdef4 hdef5 hlim hab hdef_prev hm3_5' hm5_5' hm3_6 hm5_6 hw4)

/- ## Section 5: Main assembly proving `OMA.R_..._H2_R1.H2` -/

lemma main_factored {n e5 p3 e3' p4 e4 p5 e5' p6 e6 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he5_lo : 2 ≤ e5) (he5_hi : e5 ≤ 22)
    (he3' : 1 ≤ e3') (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_lo : 11 ≤ p3) (hp3_hi : p3 ≤ 31)
    (h52 : e5 = 2 → p3 ≤ 29)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hn_eq : n = 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) :
    n.Pseudoperfect := by
  have he5_mem : e5 ∈ E5_ALL := by interval_cases e5 <;> decide
  have hp3_mem : p3 ∈ P3_LIST := by
    interval_cases p3 <;> first | decide | (exfalso; exact absurd hp3 (by decide))
  have hp3_le : p3 ≤ p3Max e5 := by
    unfold p3Max
    by_cases h5 : e5 = 2
    · subst h5; exact h52 rfl
    · simp [beq_false h5]; exact hp3_hi
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h34 : p3 + 2 ≤ p4 := by omega
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  have hq13 : 13 ≤ p4 := by omega
  have hr17 : 17 ≤ p5 := by
    by_contra hlt; have : p5 = 15 := by omega
    subst this; exact absurd hp5 (by decide)
  have hs19 : 19 ≤ p6 := by omega
  set w2 := 9 * 5 ^ e5
  set w3 := w2 * p3 ^ e3'
  set w4 := w3 * p4 ^ e4
  set w5 := w4 * p5 ^ e5'
  set s2 := 13 * powSum 5 e5
  set s3 := s2 * powSum p3 e3'
  set s4 := s3 * powSum p4 e4
  set s5 := s4 * powSum p5 e5'
  have hw2_pos : 0 < w2 := Nat.mul_pos (by decide : 0 < 9) (pow_pos (by decide : 0 < 5) e5)
  have hw3_pos : 0 < w3 := Nat.mul_pos hw2_pos (pow_pos hp3.pos e3')
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos hp4.pos e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5')
  have hw2_ge : 225 ≤ w2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo)
  have hw3_ge : 2475 ≤ w3 := Nat.mul_le_mul hw2_ge (le_trans hp3_lo (Nat.le_self_pow (by omega) p3))
  have hw4_ge : 32175 ≤ w4 := Nat.mul_le_mul hw3_ge (le_trans hq13 (Nat.le_self_pow (by omega) p4))
  have hw5_ge : 546975 ≤ w5 := Nat.mul_le_mul hw4_ge (le_trans hr17 (Nat.le_self_pow (by omega) p5))
  have hcop35 : Nat.Coprime (3 ^ 2) (5 ^ e5) := coprime_pow_of_lt Nat.prime_three Nat.prime_five (by decide)
  have hcop2_3p : Nat.Coprime w2 p3 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by decide
    dsimp only [w2]; rw [h9]
    exact Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three hp3 (by omega))
      (coprime_pow_prime_of_lt Nat.prime_five hp3 (by omega))
  have hcop2_3 : Nat.Coprime w2 (p3 ^ e3') := hcop2_3p.pow_right e3'
  have hcop3_4p : Nat.Coprime w3 p4 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by decide
    dsimp only [w3, w2]; rw [h9]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three hp4 (by omega))
      (coprime_pow_prime_of_lt Nat.prime_five hp4 (by omega))) (coprime_pow_prime_of_lt hp3 hp4 hp34)
  have hcop3_4 : Nat.Coprime w3 (p4 ^ e4) := hcop3_4p.pow_right e4
  have hcop4_5p : Nat.Coprime w4 p5 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by decide
    dsimp only [w4, w3, w2]; rw [h9]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp5 (by omega))
      (coprime_pow_prime_of_lt Nat.prime_five hp5 (by omega)))
      (coprime_pow_prime_of_lt hp3 hp5 (by omega))) (coprime_pow_prime_of_lt hp4 hp5 hp45)
  have hcop4_5 : Nat.Coprime w4 (p5 ^ e5') := hcop4_5p.pow_right e5'
  have hcop5_6p : Nat.Coprime w5 p6 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by decide
    dsimp only [w5, w4, w3, w2]; rw [h9]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_pow_prime_of_lt Nat.prime_three hp6 (by omega))
      (coprime_pow_prime_of_lt Nat.prime_five hp6 (by omega)))
      (coprime_pow_prime_of_lt hp3 hp6 (by omega)))
      (coprime_pow_prime_of_lt hp4 hp6 (by omega))) (coprime_pow_prime_of_lt hp5 hp6 hp56)
  have hcop5_6 : Nat.Coprime w5 (p6 ^ e6) := hcop5_6p.pow_right e6
  have hsig_w2 : sigma 1 w2 = s2 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by decide
    have h13 : (13 : ℕ) = powSum 3 2 := by decide
    dsimp only [w2, s2]; rw [h9, h13, sigma_mul_coprime hcop35, powSum_eq_sigma Nat.prime_three, powSum_eq_sigma Nat.prime_five]
  have hsig_w3 : sigma 1 w3 = s3 := by dsimp only [w3, s3]; rw [sigma_mul_coprime hcop2_3, hsig_w2, powSum_eq_sigma hp3]
  have hsig_w4 : sigma 1 w4 = s4 := by dsimp only [w4, s4]; rw [sigma_mul_coprime hcop3_4, hsig_w3, powSum_eq_sigma hp4]
  have hsig_w5 : sigma 1 w5 = s5 := by dsimp only [w5, s5]; rw [sigma_mul_coprime hcop4_5, hsig_w4, powSum_eq_sigma hp5]
  have hsig_n : sigma 1 n = s5 * powSum p6 e6 := by rw [hn_eq, sigma_mul_coprime hcop5_6, hsig_w5, powSum_eq_sigma hp6]
  have hdef_w3 : s3 < 2 * w3 := by
    rw [← hsig_w3]; apply deficient_sigma_lt (hprim w3 (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact ⟨p4 ^ e4 * p5 ^ e5' * p6 ^ e6, by ring⟩
    · rw [hn_eq]
      have h1 : 1 < p4 ^ e4 * p5 ^ e5' * p6 ^ e6 := by
        have : 13 * 17 * 19 ≤ p4 ^ e4 * p5 ^ e5' * p6 ^ e6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq13 (Nat.le_self_pow (by omega) p4))
            (le_trans hr17 (Nat.le_self_pow (by omega) p5))) (le_trans hs19 (Nat.le_self_pow (by omega) p6))
        omega
      have : w3 * (p4 ^ e4 * p5 ^ e5' * p6 ^ e6) = w3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 := by ring
      rw [← this]; exact lt_mul_of_one_lt_right hw3_pos h1
  have hdef_w4 : s4 < 2 * w4 := by
    rw [← hsig_w4]; apply deficient_sigma_lt (hprim w4 (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact ⟨p5 ^ e5' * p6 ^ e6, by ring⟩
    · rw [hn_eq]
      have h1 : 1 < p5 ^ e5' * p6 ^ e6 := by
        have : 17 * 19 ≤ p5 ^ e5' * p6 ^ e6 :=
          Nat.mul_le_mul (le_trans hr17 (Nat.le_self_pow (by omega) p5))
            (le_trans hs19 (Nat.le_self_pow (by omega) p6))
        omega
      have : w4 * (p5 ^ e5' * p6 ^ e6) = w4 * p5 ^ e5' * p6 ^ e6 := by ring
      rw [← this]; exact lt_mul_of_one_lt_right hw4_pos h1
  have hdef_w5 : s5 < 2 * w5 := by
    rw [← hsig_w5]; apply deficient_sigma_lt (hprim w5 (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact dvd_mul_right w5 _
    · rw [hn_eq]
      exact lt_mul_of_one_lt_right hw5_pos (lt_of_lt_of_le (by omega : 1 < p6) (Nat.le_self_pow (by omega) p6))
  have hdef_prev6 : ∀ j, j < e6 → s5 * powSum p6 j < 2 * (w5 * p6 ^ j) := by
    intro j hj
    have hcopj : Nat.Coprime w5 (p6 ^ j) := hcop5_6p.pow_right j
    have hsigj : sigma 1 (w5 * p6 ^ j) = s5 * powSum p6 j := by
      rw [sigma_mul_coprime hcopj, hsig_w5, powSum_eq_sigma hp6]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w5 * p6 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w5 (Nat.pow_dvd_pow p6 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp6.one_lt hj) hw5_pos
  have hab_raw : 2 * (w5 * p6 ^ e6) < s5 * powSum p6 e6 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n
      unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rwa [hsig_n, hn_eq] at h2n
  obtain ⟨hd3_36, hd4_12⟩ := w6h2_d3_d4 he5_mem hp3_mem hp3_le he3' he4 he5' he6
    hp3 hp4 hp5 hp6 hp34 hp45 hp56 (by rwa [← hn_eq]) hdef_w3 hdef_w4 hab_raw
  obtain ⟨U3, hcov3, hrat3⟩ := covBad_w3 hp3_mem he5_lo he3'
  have hH_le : HOfP3 p3 ≤ 67 := HOfP3_le67 p3
  have hstep4 : (1 + 1) * p4 + HOfP3 p3 ≤ U3 := by
    have hab3 := ab_tail3 hp4.one_lt hp5.one_lt hp6.one_lt (by omega : 1 < p4) (by omega : 1 < p4 + 2)
      (by omega : 1 < p4 + 4) le_rfl h45 (by omega) hab_raw
    have ht3 := d_bound_tail3 hdef_w3 (by omega) hab3
    have h1 : 36 * (p4 - 1) ≤ (2 * w3 - s3) * (p4 - 1) := Nat.mul_le_mul_right _ hd3_36
    change 80 * w3 ≤ 100 * U3 at hrat3
    omega
  have hcov4 := covBad_lift_new_prime_pow hp4 hw3_pos hcop3_4p hcov3 (bad_le_of_p3 p3) (bad_run_of_p3 p3) hstep4 e4
  set U4 := p4 ^ e4 * U3
  have hrat4 : 80 * w4 ≤ 100 * U4 := by
    change 80 * w3 ≤ 100 * U3 at hrat3
    have h1 := Nat.mul_le_mul_left (p4 ^ e4) hrat3
    change 80 * (w3 * p4 ^ e4) ≤ 100 * (p4 ^ e4 * U3)
    linarith only [h1, show p4 ^ e4 * (80 * w3) = 80 * (w3 * p4 ^ e4) by ring,
      show p4 ^ e4 * (100 * U3) = 100 * (p4 ^ e4 * U3) by ring]
  have hstep5 : (1 + 1) * p5 + HOfP3 p3 ≤ U4 := by
    have hab2 := ab_tail2 hp5.one_lt hp6.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2) le_rfl h56 hab_raw
    have ht2 := d_bound_tail2 hdef_w4 (by omega) hab2
    have h1 : 12 * (p5 - 1) ≤ (2 * w4 - s4) * (p5 - 1) := Nat.mul_le_mul_right _ hd4_12
    omega
  have hcov5 := covBad_lift_new_prime_pow hp5 hw4_pos hcop4_5p hcov4 (bad_le_of_p3 p3) (bad_run_of_p3 p3) hstep5 e5'
  set U5 := p5 ^ e5' * U4
  have hrat5 : 80 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (p5 ^ e5') hrat4
    change 80 * (w4 * p5 ^ e5') ≤ 100 * (p5 ^ e5' * U4)
    linarith only [h1, show p5 ^ e5' * (80 * w4) = 80 * (w4 * p5 ^ e5') by ring,
      show p5 ^ e5' * (100 * U4) = 100 * (p5 ^ e5' * U4) by ring]
  have hstep6 : (1 + 1) * p6 + HOfP3 p3 ≤ U5 := by
    by_cases hbig : LIM5 ≤ w5
    · have hw5p6 : w5 * p6 < LIMIT :=
        lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)) (by rwa [← hn_eq])
      have h1 : LIM5 * p6 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_right p6 hbig) hw5p6
      dsimp [LIM5, LIMIT] at h1 hbig
      omega
    · have hw5_lt : 9 * 5 ^ e5 * p3 ^ e3' * p4 ^ e4 * p5 ^ e5' < LIM5 := by
        dsimp only [w5, w4, w3, w2] at hbig; omega
      have hd5_6 := w6h2_d5_small he5_mem hp3_mem hp3_le he3' he4 he5' he6
        hp3 hp4 hp5 hp6 hp34 hp45 hp56 hw5_lt hdef_w3 hdef_w4 hdef_w5 hd4_12 hab_raw
      have hab1 := ab_tail1 hp6.one_lt hp6.one_lt le_rfl hab_raw
      have ht1 := d_bound_tail1 hdef_w5 (by omega) hab1
      have h1 : 6 * (p6 - 1) ≤ (2 * w5 - s5) * (p6 - 1) := Nat.mul_le_mul_right _ hd5_6
      omega
  have hcov_n := covBad_lift_new_prime_pow hp6 hw5_pos hcop5_6p hcov5 (bad_le_of_p3 p3) (bad_run_of_p3 p3) hstep6 e6
  rw [← hn_eq] at hcov_n
  set Un := p6 ^ e6 * U5
  have hrat_n : 80 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    rw [hn_eq]
    change 80 * (w5 * p6 ^ e6) ≤ 100 * (p6 ^ e6 * U5)
    linarith only [h1, show p6 ^ e6 * (80 * w5) = 80 * (w5 * p6 ^ e6) by ring,
      show p6 ^ e6 * (100 * U5) = 100 * (p6 ^ e6 * U5) by ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp6 hs19 he6 (by rwa [hsig_w5]) hcop5_6
    rwa [← hn_eq] at this
  have hE_eq : E = s5 * powSum p6 e6 - 2 * (w5 * p6 ^ e6) := by dsimp only [E]; rw [hsig_n, hn_eq]
  have hnot_sq := w6h2_sq_not_7_11_67 he5_lo he5_hi hp3_mem hp3_le he3' he4 he5' he6
    hp3 hp4 hp5 hp6 hp34 hp45 hp56 (by rwa [← hn_eq]) hdef_w3 hdef_w4 hdef_w5 hab_raw hdef_prev6
  have hnot_22 := w6h2_e22_not_2_22 he5_lo he5_hi hp3_mem hp3_le he3' he4 he5' he6
    hp3 hp4 hp5 hp6 hp34 hp45 hp56 (by rwa [← hn_eq]) hdef_w3 hdef_w4 hdef_w5 hab_raw hdef_prev6
  by_cases hE36 : p3 = 29 ∧ E = 36
  · obtain ⟨hp29, hE_is36⟩ := hE36
    by_cases hp4_31 : p4 = 31
    · have h5n : 5 ∣ n := by
        rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _
      have h31n : 31 ∣ n := by
        rw [hn_eq]; dsimp only [w5, w4]; rw [hp4_31]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega)) _) _) _
      have hn_gt31 : 31 < n := by
        have : w5 ≤ n := by rw [hn_eq]; exact Nat.le_mul_of_pos_right w5 (pow_pos hp6.pos e6)
        omega
      have hsub : ({5, 31} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨h5n, by omega⟩
        · exact Nat.mem_properDivisors.mpr ⟨h31n, hn_gt31⟩
      have hsum : ∑ d ∈ ({5, 31} : Finset ℕ), d = E := by
        rw [hE_is36]; decide
      exact pseudoperfect_of_excess_subset hab_n hsub hsum
    · have hp4_37 : 37 ≤ p4 := by
        by_contra hlt
        have : p4 = 31 ∨ p4 = 33 ∨ p4 = 35 := by omega
        rcases this with h | h | h
        · exact hp4_31 h
        · subst h; exact absurd hp4 (by decide)
        · subst h; exact absurd hp4 (by decide)
      subst hp29
      have hne36 := w6h2_e36_not_36 he5_lo he5_hi he3' he4 he5' he6 hp4 hp5 hp6 hp4_37 hp45 hp56
        (by rwa [← hn_eq]) hdef_w3 hdef_w4 hdef_w5 hab_raw hdef_prev6
      exact absurd (hE_eq ▸ hE_is36) hne36
  · have hE_not_bad : E ∉ badOfP3 p3 := by
      unfold badOfP3
      split_ifs with h29 h31
      · rw [hE_eq]; simp [BAD_29]
        refine ⟨hnot_22.1, hnot_sq.1, hnot_sq.2.1, hnot_22.2, ?_⟩
        intro h36; exact hE36 ⟨h29, hE_eq.trans h36⟩
      · rw [hE_eq]; simp [BAD_31]
        exact ⟨hnot_22.1, hnot_sq.1, hnot_sq.2.1, hnot_22.2, hnot_sq.2.2⟩
      · rw [hE_eq]; simp [BAD_A]
        exact ⟨hnot_22.1, hnot_sq.1, hnot_sq.2.1, hnot_22.2⟩
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by omega, hE_not_bad⟩
    exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro n p q r s hsize _hodd hab_n hprim _h7 hsort he3_eq he5_lo he5_hi hp_lo hp_hi h52
  have hn_ne0 : n ≠ 0 := hab_n.pos.ne'
  have hpw : ([3, 5, p, q, r, s] : List ℕ).Pairwise (· < ·) := by
    rw [← hsort]; exact n.primeFactors.sortedLT_sort.pairwise
  have hmem_pf : ∀ x ∈ ([3, 5, p, q, r, s] : List ℕ), x ∈ n.primeFactors := by
    intro x hx; rw [← hsort] at hx; exact (Finset.mem_sort (r := (· ≤ ·))).mp hx
  have hpw1 := (List.pairwise_cons.mp hpw).2
  have hpw2 := (List.pairwise_cons.mp hpw1).2
  have hpw3 := (List.pairwise_cons.mp hpw2).2
  have hpw4 := (List.pairwise_cons.mp hpw3).2
  have hpq : p < q := (List.pairwise_cons.mp hpw2).1 q (by simp)
  have hqr : q < r := (List.pairwise_cons.mp hpw3).1 r (by simp)
  have hrs : r < s := (List.pairwise_cons.mp hpw4).1 s (by simp)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p (by simp))
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q (by simp))
  have hr : r.Prime := Nat.prime_of_mem_primeFactors (hmem_pf r (by simp))
  have hs : s.Prime := Nat.prime_of_mem_primeFactors (hmem_pf s (by simp))
  have hpf_eq : n.primeFactors = ({3, 5, p, q, r, s} : Finset ℕ) := by
    have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
    rw [h1, hsort]; ext x; simp
  set e5 := n.factorization 5
  set e3' := n.factorization p
  set e4 := n.factorization q
  set e5' := n.factorization r
  set e6 := n.factorization s
  have he3' : 1 ≤ e3' := hp.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p (by simp)))
  have he4 : 1 ≤ e4 := hq.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf q (by simp)))
  have he5' : 1 ≤ e5' := hr.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf r (by simp)))
  have he6 : 1 ≤ e6 := hs.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf s (by simp)))
  have hn_eq : n = 9 * 5 ^ e5 * p ^ e3' * q ^ e4 * r ^ e5' * s ^ e6 := by
    have hf := Nat.prod_factorization_pow_eq_self hn_ne0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega), Finset.prod_singleton, he3_eq] at hf
    dsimp [e5, e3', e4, e5', e6]
    linarith only [hf, show 3 ^ 2 * (5 ^ n.factorization 5 * (p ^ n.factorization p *
      (q ^ n.factorization q * (r ^ n.factorization r * s ^ n.factorization s)))) =
      9 * 5 ^ n.factorization 5 * p ^ n.factorization p *
        q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s by ring]
  exact main_factored hsize hab_n hprim he5_lo he5_hi he3' he4 he5' he6
    hp hq hr hs hp_lo hp_hi h52 hpq hqr hrs hn_eq

end OMA.OddWeirdW6H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 :=
  OMA.OddWeirdW6H2.main
