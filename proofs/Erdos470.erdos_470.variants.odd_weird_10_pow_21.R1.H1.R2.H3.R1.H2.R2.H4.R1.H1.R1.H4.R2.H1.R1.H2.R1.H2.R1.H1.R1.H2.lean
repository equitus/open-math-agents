import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2`

Proves `closes [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 349 3 (10 ^ 21)`
with **zero box-checker enumeration** (purely analytic `CovBad` proof).

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Exact `CovBad` base `315 * 311 = 97965` (`U = 95476`, 97.46%):** From one tiny `decide +kernel`
   on `315.properDivisors` (`[0..309] \ {2, 307}`), an analytic 6-case quotient/remainder decomposition
   proves `CovBad BAD315_311 97965 95476` where `BAD315_311 = [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246]`
   (`H = 1246`, `step = 1`).
2. **Unconditional 4-prime lift (`p5`, `311^(e4-1)`, `p6`, `p7`):**
   - Global abundance `97650 * s4 < 194064 * w4` forces `p5 < 475`, lifting `p5^e5` (`2 * p5 + 1246 ≤ 95476`).
   - `315.divisors` covers all residues mod `311` with sum `≤ 624`, lifting `311^(e4-1)` (`311 * 1247 + 624 ≤ U5 + 1`).
   - Size bound `n < 10 ^ 21` forces `p6 < 5720000`, lifting `p6^e6` (`2 * p6 + 1246 ≤ U5`).
   - Parity + mod-3 (`3 ∣ w6`, `Odd w6`, `6 ∣ 624 ∣ s6`) forces `6 ≤ 2 * w6 - s6`, hence `3 * p7 < w6` and
     `2 * p7 + 1246 ≤ (97 / 100) * w6 ≤ U6`, lifting `p7^e7` unconditionally.
3. **Instant mod-6 contradiction:** `3 ∣ n`, `Odd n`, `6 ∣ sigma 1 n` force `E % 6 = 0`, while every element of
   `BAD315_311` is nonzero mod 6.
-/

namespace OMA.OddWeirdBox315_311_r3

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

/- ## Section 3: Analytic `CovBad` base `315 * 311 = 97965` (`U = 95476`, `step = 1`) -/

def BAD315_PROP : List ℕ := [2, 307]
def BAD315_FULL : List ℕ := [2, 307, 310, 311, 312, 313, 314, 317, 622]
def BAD315_311 : List ℕ := [2, 307, 310, 313, 622, 625, 628, 1240, 1243, 1246]

lemma ok_props_315_311 : checkBadProps BAD315_311 1246 1 = true := by decide +kernel
lemma bad_le_315_311 : ∀ b ∈ BAD315_311, b ≤ 1246 := (checkBadProps_sound ok_props_315_311).1
lemma bad_run_315_311 : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD315_311 := (checkBadProps_sound ok_props_315_311).2
lemma bad_mod6_ne0 : ∀ b ∈ BAD315_311, b % 6 ≠ 0 := by decide +kernel

lemma ok_cov_315_prop :
    checkCovBad BAD315_PROP 307 315 309 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105] [] = true := by
  decide +kernel

lemma cov315_prop : CovBad BAD315_PROP 315 309 := by
  have h := covBad_of_check ok_cov_315_prop
  simpa using h

lemma cov315_full : ∀ a, a ≤ 624 → a ∉ BAD315_FULL →
    ∃ T ⊆ (315 : ℕ).divisors, T.sum id = a := by
  intro a ha_le ha_not
  have hne : a ≠ 2 ∧ a ≠ 307 ∧ a ≠ 310 ∧ a ≠ 311 ∧ a ≠ 312 ∧ a ≠ 313 ∧ a ≠ 314 ∧ a ≠ 317 ∧ a ≠ 622 := by
    simp only [BAD315_FULL, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha_not
    exact ⟨ha_not.1, ha_not.2.1, ha_not.2.2.1, ha_not.2.2.2.1, ha_not.2.2.2.2.1,
      ha_not.2.2.2.2.2.1, ha_not.2.2.2.2.2.2.1, ha_not.2.2.2.2.2.2.2.1, ha_not.2.2.2.2.2.2.2.2⟩
  by_cases hle : a ≤ 309
  · have ha_np : a ∉ BAD315_PROP := by
      simp only [BAD315_PROP, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
    obtain ⟨T, hT, hTs⟩ := cov315_prop a ⟨hle, ha_np⟩
    exact ⟨T, hT.trans Nat.properDivisors_subset_divisors, hTs⟩
  · have hge : 315 ≤ a := by omega
    have ha'_np : a - 315 ∉ BAD315_PROP := by
      simp only [BAD315_PROP, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
    obtain ⟨T, hT, hTs⟩ := cov315_prop (a - 315) ⟨by omega, ha'_np⟩
    have hnot_in : 315 ∉ T := fun hm => (Nat.mem_properDivisors.mp (hT hm)).2.ne rfl
    have hsub : insert 315 T ⊆ (315 : ℕ).divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by norm_num⟩
      · exact Nat.properDivisors_subset_divisors (hT hdT)
    refine ⟨insert 315 T, hsub, ?_⟩
    rw [Finset.sum_insert hnot_in, id_eq, hTs]; omega

lemma rep_97965_of_ab {a b : ℕ} (ha : a ≤ 624 ∧ a ∉ BAD315_FULL) (hb : b ≤ 309 ∧ b ∉ BAD315_PROP) :
    ∃ T ⊆ (97965 : ℕ).properDivisors, T.sum id = a + 311 * b := by
  obtain ⟨T1, hT1, hT1s⟩ := cov315_full a ha.1 ha.2
  obtain ⟨T2, hT2, hT2s⟩ := cov315_prop b hb
  have hT1_sub : T1 ⊆ (97965 : ℕ).properDivisors := by
    intro d hd
    have hd315 := (Nat.mem_divisors.mp (hT1 hd)).1
    have hd_le : d ≤ 315 := Nat.le_of_dvd (by norm_num) hd315
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd315 ⟨311, by norm_num⟩, by omega⟩
  have hT2_sub : T2.image (· * 311) ⊆ (97965 : ℕ).properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    have hdp := Nat.mem_properDivisors.mp (hT2 hd)
    exact Nat.mem_properDivisors.mpr ⟨show d * 311 ∣ 315 * 311 from Nat.mul_dvd_mul_right hdp.1 311, by omega⟩
  have hdisj : Disjoint T1 (T2.image (· * 311)) := by
    apply disjoint_image_mul_of_not_dvd
    intro d hd h311
    have hd315 := (Nat.mem_divisors.mp (hT1 hd)).1
    exact absurd (dvd_trans h311 hd315) (by norm_num)
  refine ⟨T1 ∪ T2.image (· * 311), Finset.union_subset hT1_sub hT2_sub, ?_⟩
  rw [Finset.sum_union hdisj, sum_image_mul_right (by norm_num : 0 < 311), hT1s, hT2s]; ring

lemma covBad_base_315_311 : CovBad BAD315_311 97965 95476 := by
  intro x ⟨hx_le, hx_not⟩
  have hne : x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 313 ∧ x ≠ 622 ∧ x ≠ 625 ∧ x ≠ 628 ∧ x ≠ 1240 ∧ x ≠ 1243 ∧ x ≠ 1246 := by
    simp only [BAD315_311, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx_not
    exact ⟨hx_not.1, hx_not.2.1, hx_not.2.2.1, hx_not.2.2.2.1, hx_not.2.2.2.2.1,
      hx_not.2.2.2.2.2.1, hx_not.2.2.2.2.2.2.1, hx_not.2.2.2.2.2.2.2.1, hx_not.2.2.2.2.2.2.2.2.1, hx_not.2.2.2.2.2.2.2.2.2⟩
  set q := x / 311
  set r := x % 311
  have hqr : x = 311 * q + r := by have := Nat.div_add_mod x 311; omega
  have hr_lt : r < 311 := Nat.mod_lt x (by norm_num)
  have hq_le : q ≤ 306 := by omega
  have hfull_of : ∀ a, a ≤ 624 → a ≠ 2 → a ≠ 307 → a ≠ 310 → a ≠ 311 → a ≠ 312 → a ≠ 313 → a ≠ 314 → a ≠ 317 → a ≠ 622 →
      a ≤ 624 ∧ a ∉ BAD315_FULL := by
    intro a hle h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨hle, ?_⟩; simp only [BAD315_FULL, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  have hprop_of : ∀ b, b ≤ 309 → b ≠ 2 → b ≠ 307 → b ≤ 309 ∧ b ∉ BAD315_PROP := by
    intro b hle h1 h2
    refine ⟨hle, ?_⟩; simp only [BAD315_PROP, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  have hgo : ∀ a b, a + 311 * b = x → (a ≤ 624 ∧ a ∉ BAD315_FULL) → (b ≤ 309 ∧ b ∉ BAD315_PROP) →
      ∃ T ⊆ (97965 : ℕ).properDivisors, T.sum id = x := by
    intro a b hab ha hb; obtain ⟨T, hT, hTs⟩ := rep_97965_of_ab ha hb; exact ⟨T, hT, by omega⟩
  by_cases hq0 : q = 0
  · exact hgo r 0 (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 0 (by omega) (by omega) (by omega))
  by_cases hq1 : q = 1
  · by_cases hr1 : r = 307 ∨ r = 310
    · exact hgo (311 + r) 0 (by omega) (hfull_of (311 + r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 0 (by omega) (by omega) (by omega))
    · exact hgo r 1 (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 1 (by omega) (by omega) (by omega))
  by_cases hq2 : q = 2
  · by_cases hr2 : r = 1 ∨ r = 2
    · exact hgo (622 + r) 0 (by omega) (hfull_of (622 + r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 0 (by omega) (by omega) (by omega))
    · exact hgo (311 + r) 1 (by omega) (hfull_of (311 + r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 1 (by omega) (by omega) (by omega))
  by_cases hq3 : q = 3
  · by_cases hr3 : r = 2
    · exact hgo 624 1 (by omega) (hfull_of 624 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 1 (by omega) (by omega) (by omega))
    · exact hgo r 3 (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 3 (by omega) (by omega) (by omega))
  by_cases hq4 : q = 4
  · by_cases hr4 : r = 307 ∨ r = 310
    · exact hgo (311 + r) 3 (by omega) (hfull_of (311 + r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 3 (by omega) (by omega) (by omega))
    · exact hgo r 4 (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of 4 (by omega) (by omega) (by omega))
  by_cases hr_two : r = 2
  · exact hgo 624 (q - 2) (by omega) (hfull_of 624 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of (q - 2) (by omega) (by omega) (by omega))
  by_cases hr_hi : r = 307 ∨ r = 310
  · exact hgo (311 + r) (q - 1) (by omega) (hfull_of (311 + r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of (q - 1) (by omega) (by omega) (by omega))
  exact hgo r q (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (hprop_of q (by omega) (by omega) (by omega))

lemma modCover_315_311 : ∀ r < 311, ∃ S ⊆ (315 : ℕ).divisors, S.sum id % 311 = r ∧ S.sum id ≤ 624 := by
  intro r hr
  have hfull_of : ∀ a, a ≤ 624 → a ≠ 2 → a ≠ 307 → a ≠ 310 → a ≠ 311 → a ≠ 312 → a ≠ 313 → a ≠ 314 → a ≠ 317 → a ≠ 622 →
      a ≤ 624 ∧ a ∉ BAD315_FULL := by
    intro a hle h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨hle, ?_⟩; simp only [BAD315_FULL, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  by_cases h2 : r = 2
  · obtain ⟨S, hS, hSs⟩ := cov315_full 624 (by omega) (hfull_of 624 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
    exact ⟨S, hS, by omega, by omega⟩
  by_cases h307 : r = 307
  · obtain ⟨S, hS, hSs⟩ := cov315_full 618 (by omega) (hfull_of 618 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
    exact ⟨S, hS, by omega, by omega⟩
  by_cases h310 : r = 310
  · obtain ⟨S, hS, hSs⟩ := cov315_full 621 (by omega) (hfull_of 621 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
    exact ⟨S, hS, by omega, by omega⟩
  obtain ⟨S, hS, hSs⟩ := cov315_full r (by omega) (hfull_of r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2
  exact ⟨S, hS, by rw [hSs, Nat.mod_eq_of_lt hr], by omega⟩

/- ## Section 4: Global `p5` bound, `d6 ≥ 6`, and unconditional 4-prime `CovBad` lift -/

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

lemma global_p5_lt {e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_lo : 313 ≤ p5) (hp56 : p5 + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7)
    (hdef4 : 624 * powSum 311 e4 < 2 * (315 * 311 ^ e4))
    (hab_raw : 2 * (315 * 311 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      624 * powSum 311 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) :
    p5 < 475 := by
  set w4 := 315 * 311 ^ e4
  set s4 := 624 * powSum 311 e4
  have hs4_rat : 97650 * s4 < 194064 * w4 := by
    have h311 := powSum_mul_sub_lt 311 (by norm_num) e4
    have hm := Nat.mul_lt_mul_of_pos_left h311 (by norm_num : 0 < 315 * 624)
    have hl : 315 * 624 * (310 * powSum 311 e4) = 97650 * s4 := by dsimp only [s4]; ring
    have hr : 315 * 624 * (311 * 311 ^ e4) = 194064 * w4 := by dsimp only [w4]; ring
    rwa [hl, hr] at hm
  have hab3 : 2 * w4 * (p5 - 1) * (p5 + 1) * (p5 + 3) < s4 * p5 * (p5 + 2) * (p5 + 4) := by
    have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2)
      (by omega : 1 < p5 + 4) le_rfl hp56 (by omega) hab_raw
    have ha : (p5 + 2) - 1 = p5 + 1 := by omega
    have hb : (p5 + 4) - 1 = p5 + 3 := by omega
    simpa [ha, hb] using h0
  have hd3 : (2 * w4 - s4) * (p5 - 1) < 3 * s4 := d_bound_tail3 hdef4 (by omega) hab3
  have hmul : 97650 * ((2 * w4 - s4) * (p5 - 1)) < 97650 * (3 * s4) :=
    Nat.mul_lt_mul_of_pos_left hd3 (by norm_num)
  have hd_lo : 1236 * w4 ≤ 97650 * (2 * w4 - s4) := by
    have hsub : 97650 * (2 * w4 - s4) + 97650 * s4 = 195300 * w4 := by
      have : 2 * w4 - s4 + s4 = 2 * w4 := by omega
      calc 97650 * (2 * w4 - s4) + 97650 * s4 = 97650 * (2 * w4 - s4 + s4) := by ring
        _ = 97650 * (2 * w4) := by rw [this]
        _ = 195300 * w4 := by ring
    omega
  have hlo_p : (1236 * (p5 - 1)) * w4 < (3 * 194064) * w4 := by
    have h1 : (1236 * w4) * (p5 - 1) ≤ (97650 * (2 * w4 - s4)) * (p5 - 1) := Nat.mul_le_mul_right (p5 - 1) hd_lo
    have ha : (1236 * (p5 - 1)) * w4 = (1236 * w4) * (p5 - 1) := by ring
    have hb : (97650 * (2 * w4 - s4)) * (p5 - 1) = 97650 * ((2 * w4 - s4) * (p5 - 1)) := by ring
    have hc : 97650 * (3 * s4) = 3 * (97650 * s4) := by ring
    have hd' : (3 * 194064) * w4 = 3 * (194064 * w4) := by ring
    omega
  have hfin := lt_of_mul_lt_mul_right hlo_p (Nat.zero_le _)
  omega

lemma d6_mul_p7_lt {w6 s6 p7 e7 : ℕ} (hp7 : 1 < p7) (hdef6 : s6 < 2 * w6)
    (hab : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7) :
    (2 * w6 - s6) * p7 < 2 * w6 := by
  have hps : (p7 - 1) * powSum p7 e7 < p7 * p7 ^ e7 := powSum_mul_sub_lt p7 hp7 e7
  have h1 : (p7 - 1) * (2 * (w6 * p7 ^ e7)) < (p7 - 1) * (s6 * powSum p7 e7) :=
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h2 : (p7 - 1) * (s6 * powSum p7 e7) = s6 * ((p7 - 1) * powSum p7 e7) := by ring
  have h3 : s6 * ((p7 - 1) * powSum p7 e7) ≤ s6 * (p7 * p7 ^ e7) := Nat.mul_le_mul_left s6 (le_of_lt hps)
  have h4 : (2 * w6 * (p7 - 1)) * p7 ^ e7 < (s6 * p7) * p7 ^ e7 := by
    have ha : (2 * w6 * (p7 - 1)) * p7 ^ e7 = (p7 - 1) * (2 * (w6 * p7 ^ e7)) := by ring
    have hb : (s6 * p7) * p7 ^ e7 = s6 * (p7 * p7 ^ e7) := by ring
    omega
  have h5 : 2 * w6 * (p7 - 1) < s6 * p7 := lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
  have h6 : 2 * w6 * (p7 - 1) + 2 * w6 = 2 * w6 * p7 := by
    have : (p7 - 1) + 1 = p7 := by omega
    calc 2 * w6 * (p7 - 1) + 2 * w6 = 2 * w6 * ((p7 - 1) + 1) := by ring
      _ = 2 * w6 * p7 := by rw [this]
  have h7 : (2 * w6 - s6) * p7 + s6 * p7 = 2 * w6 * p7 := by
    have : (2 * w6 - s6) + s6 = 2 * w6 := by omega
    calc (2 * w6 - s6) * p7 + s6 * p7 = ((2 * w6 - s6) + s6) * p7 := by ring
      _ = 2 * w6 * p7 := by rw [this]
  omega

lemma d6_ge6_of_odd_3_6 {w s : ℕ} (hodd : Odd w) (h3 : 3 ∣ w) (h6 : 6 ∣ s) (hdef : s < 2 * w) :
    6 ≤ 2 * w - s := by
  rcases hodd with ⟨k, hk⟩; rcases h3 with ⟨a, ha⟩; rcases h6 with ⟨m, hm⟩; omega

lemma excess_mod6_zero {n sn : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h6 : 6 ∣ sn) (hab : 2 * n < sn) :
    (sn - 2 * n) % 6 = 0 := by
  rcases hodd with ⟨k, hk⟩; rcases h3 with ⟨a, ha⟩; rcases h6 with ⟨m, hm⟩; omega

lemma coprime_315_gt7 {q : ℕ} (hq : q.Prime) (hq7 : 7 < q) : Nat.Coprime 315 q := by
  have h315 : 315 = 3 ^ 2 * 5 * 7 := by norm_num
  rw [h315]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt Nat.prime_three hq (by omega))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega)))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega))

lemma coprime_w4_gt311 {q : ℕ} (e4 : ℕ) (hq : q.Prime) (hq311 : 311 < q) :
    Nat.Coprime (315 * 311 ^ e4) q :=
  Nat.Coprime.mul_left (coprime_315_gt7 hq (by omega))
    (coprime_pow_prime_of_lt (by norm_num) hq hq311)

/- ## Section 5: Main assembly for `315_311_r3` -/

lemma main_factored {n e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he4 : 1 ≤ e4) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_lo : 313 ≤ p5) (hp56 : p5 + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hn_eq : n = 315 * 311 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) :
    n.Pseudoperfect := by
  set w4 := 315 * 311 ^ e4
  set s4 := 624 * powSum 311 e4
  set w5 := w4 * p5 ^ e5
  set w6 := w5 * p6 ^ e6
  set s5 := s4 * powSum p5 e5
  set s6 := s5 * powSum p6 e6
  have hw4_pos : 0 < w4 := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop45p : Nat.Coprime w4 p5 := coprime_w4_gt311 e4 hp5 (by omega)
  have hcop45 : Nat.Coprime w4 (p5 ^ e5) := hcop45p.pow_right e5
  have hcop56p : Nat.Coprime w5 p6 :=
    Nat.Coprime.mul_left (coprime_w4_gt311 e4 hp6 (by omega))
      (coprime_pow_prime_of_lt hp5 hp6 (by omega))
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w4_gt311 e4 hp7 (by omega))
      (coprime_pow_prime_of_lt hp5 hp7 (by omega)))
      (coprime_pow_prime_of_lt hp6 hp7 (by omega))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hsig4 : sigma 1 w4 = s4 := by
    have hc : Nat.Coprime 315 (311 ^ e4) := (coprime_315_gt7 (by norm_num) (by norm_num)).pow_right e4
    dsimp only [w4, s4]
    rw [sigma_mul_coprime hc, powSum_eq_sigma (by norm_num : Nat.Prime 311)]
    have h315 : sigma 1 315 = 624 := by
      have h1 : 315 = 3 ^ 2 * 5 * 7 := by norm_num
      have hc1 : Nat.Coprime (3 ^ 2) 5 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
      have hc2 : Nat.Coprime (3 ^ 2 * 5) 7 := Nat.Coprime.mul_left
        (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))
      rw [h1, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
      have h3 : sigma 1 (3 ^ 2) = 13 := by have := (powSum_eq_sigma Nat.prime_three 2).symm; simpa [powSum] using this
      have h5 : sigma 1 5 = 6 := by have := (powSum_eq_sigma (by decide : Nat.Prime 5) 1).symm; simpa [powSum] using this
      have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
      rw [h3, h5, h7]
    rw [h315]
  have hsig5 : sigma 1 w5 = s5 := by dsimp only [w5, s5]; rw [sigma_mul_coprime hcop45, hsig4, powSum_eq_sigma hp5]
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig_n : sigma 1 n = s6 * powSum p7 e7 := by rw [hn_eq, sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef4 : s4 < 2 * w4 := by
    rw [← hsig4]; exact hdef_of_fac hw4_pos
      (hgt1_mul (hgt1_mul (hgt1_pow hp5.one_lt he5) (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]; exact hdef_of_fac hw6_pos (hgt1_pow hp7.one_lt he7) hn_eq
  have hab_raw : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n
      unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rwa [hsig_n, hn_eq] at h2n
  -- Lift 1: p5^e5 onto 97965 = 315 * 311
  have hp5_lt : p5 < 475 := global_p5_lt hp5 hp6 hp7 hp5_lo hp56 hp67 hdef4 (by simpa [w6, w5, w4, s6, s5, s4] using hab_raw)
  have hcop05 : Nat.Coprime 97965 p5 := by
    have h := coprime_w4_gt311 1 hp5 (by omega); simpa using h
  have hcov1 := covBad_lift_new_prime_pow hp5 (by norm_num : 0 < 97965) hcop05 covBad_base_315_311
    bad_le_315_311 bad_run_315_311 (by omega : (1 + 1) * p5 + 1246 ≤ 95476) e5
  set U1 := p5 ^ e5 * 95476
  have hp5_ge : 313 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)
  have hU1_ge : 313 * 95476 ≤ U1 := Nat.mul_le_mul_right 95476 hp5_ge
  have hm1_pos : 0 < 97965 * p5 ^ e5 := Nat.mul_pos (by norm_num) (pow_pos hp5.pos e5)
  -- Lift 2: 311^(e4-1) via modCover_315_311
  have hB315 : ∀ b ∈ (315 : ℕ).divisors, b ∣ 97965 * p5 ^ e5 ∧ ¬ 311 ∣ b := by
    intro b hb
    have hb315 := (Nat.mem_divisors.mp hb).1
    exact ⟨dvd_mul_of_dvd_left (dvd_trans hb315 ⟨311, by norm_num⟩) _,
      fun h311 => absurd (dvd_trans h311 hb315) (by norm_num)⟩
  have hcov2 := covBad_lift_same_prime_pow (by norm_num : Nat.Prime 311) hm1_pos hcov1 bad_le_315_311
    hB315 modCover_315_311 (by omega : 311 * (1246 + 1) + 624 ≤ U1 + 1) (e4 - 1)
  have hm5_eq : 97965 * p5 ^ e5 * 311 ^ (e4 - 1) = w5 := by
    have h311 : 311 ^ 1 * 311 ^ (e4 - 1) = 311 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
    calc 97965 * p5 ^ e5 * 311 ^ (e4 - 1) = 315 * (311 ^ 1 * 311 ^ (e4 - 1)) * p5 ^ e5 := by ring
      _ = w5 := by dsimp only [w5, w4]; rw [h311]
  set U5 := 311 ^ (e4 - 1) * U1
  have hcov5 : CovBad BAD315_311 w5 U5 := by rwa [hm5_eq] at hcov2
  have hU5_ge : 313 * 95476 ≤ U5 := le_trans hU1_ge (Nat.le_mul_of_pos_left U1 (pow_pos (by norm_num : 0 < 311) (e4 - 1)))
  have hrat5 : 97 * w5 ≤ 100 * U5 := by
    have hbase : 97 * 97965 ≤ 100 * 95476 := by norm_num
    have h1 := Nat.mul_le_mul_left (311 ^ (e4 - 1) * p5 ^ e5) hbase
    have hm : 311 ^ (e4 - 1) * p5 ^ e5 * 97965 = w5 := by rw [← hm5_eq]; ring
    linarith only [h1,
      show 311 ^ (e4 - 1) * p5 ^ e5 * (97 * 97965) = 97 * w5 by rw [← hm]; ring,
      show 311 ^ (e4 - 1) * p5 ^ e5 * (100 * 95476) = 100 * U5 by dsimp only [U5, U1]; ring]
  have hw5_ge : 30663045 ≤ w5 := by
    have h311p : 311 ≤ 311 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 311
    have h1 : 315 * 311 * 313 ≤ w5 := Nat.mul_le_mul (Nat.mul_le_mul_left 315 h311p) hp5_ge
    have h2 : 30663045 = 315 * 311 * 313 := by norm_num
    rw [h2]; exact h1
  -- Lift 3: p6^e6 via size cap
  have hp6_lt : p6 < 5720000 := by
    by_contra hge
    have hge' : 5720000 ≤ p6 := not_lt.mp hge
    have h1 : 5720000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 5720000 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 30663045 * 5720000 * 5720000 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_315_311 bad_run_315_311
    (by omega : (1 + 1) * p6 + 1246 ≤ U5) e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 97 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (97 * w5) = 97 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 30663045 * 315 ≤ w6 :=
    Nat.mul_le_mul hw5_ge (le_trans (by omega : 315 ≤ p6) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
  -- Lift 4: p7^e7 unconditionally via d6 >= 6 => 3 * p7 < w6 => 2 * p7 + 1246 <= U6
  have h3_w6 : 3 ∣ w6 := by
    dsimp only [w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨105, by norm_num⟩ : 3 ∣ 315) _) _) _
  have hodd_w6 : Odd w6 := by
    have h315 : Odd 315 := ⟨157, by norm_num⟩
    have h311 : Odd 311 := ⟨155, by norm_num⟩
    have hp5_odd : Odd p5 := hp5.odd_of_ne_two (by omega)
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by omega)
    dsimp only [w6, w5, w4]
    exact ((h315.mul h311.pow).mul hp5_odd.pow).mul hp6_odd.pow
  have h6_s6 : 6 ∣ s6 := by
    dsimp only [s6, s5, s4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (⟨104, by norm_num⟩ : 6 ∣ 624) _) _) _
  have hd6_ge6 : 6 ≤ 2 * w6 - s6 := d6_ge6_of_odd_3_6 hodd_w6 h3_w6 h6_s6 hdef6
  have hp7_mul : 3 * p7 < w6 := by
    have hlt := d6_mul_p7_lt hp7.one_lt hdef6 hab_raw
    have h1 : 6 * p7 ≤ (2 * w6 - s6) * p7 := Nat.mul_le_mul_right p7 hd6_ge6
    omega
  have hstep7 : (1 + 1) * p7 + 1246 ≤ U6 := by linarith only [hp7_mul, hw6_ge, hrat6]
  have hcov_n := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_315_311 bad_run_315_311 hstep7 e7
  rw [← hn_eq] at hcov_n
  set Un := p7 ^ e7 * U6
  have hrat_n : 97 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    rw [hn_eq]
    linarith only [h1, show p7 ^ e7 * (97 * w6) = 97 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * Un by dsimp [Un]; ring]
  -- Final mod-6 contradiction (ZERO box checking!)
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp7 (by omega) he7 (by rwa [hsig6]) hcop67
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD315_311 := by
    intro hmem
    have hodd_n : Odd n := by
      have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by omega)
      rw [hn_eq]; exact hodd_w6.mul hp7_odd.pow
    have h3_n : 3 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h3_w6 _
    have h6_sn : 6 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h6_s6 _
    have hmod6 : E % 6 = 0 := excess_mod6_zero hodd_n h3_n h6_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    exact bad_mod6_ne0 E hmem hmod6
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, _, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, _, hx3e⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  dsimp only at hx4_le
  have he1 : x1.2 = 2 := (hx1e rfl).symm
  have he2 : x2.2 = 1 := (hx2e rfl).symm
  have he3 : x3.2 = 1 := (hx3e rfl).symm
  rcases ys with _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp5_lo, _, hp5, _, he5, hp56, _, hp6, _, he6, hp67, _, hp7, _, he7, _⟩
    have hn_eq : n = 315 * 311 ^ x4.2 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p,
        he1, he2, he3, pow_one]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx4_le hp5 hp6 hp7 (by omega : 313 ≤ p5) hp56 hp67 he5 he6 he7 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox315_311_r3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.OddWeirdBox315_311_r3.main
