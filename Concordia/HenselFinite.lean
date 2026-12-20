module

public import Mathlib
public import Concordia.Organs

namespace Concordia

open Polynomial

/-- First-order Taylor expansion modulo `p^(k+1)` for an increment divisible by `p^k`. -/
public lemma eval_add_pow_mul_modEq (f : Polynomial ℤ) (b t : ℤ) (p k : ℕ) (hk : 1 ≤ k) :
    Int.ModEq ((p : ℤ) ^ (k + 1))
      (f.eval (b + (p : ℤ) ^ k * t))
      (f.eval b + f.derivative.eval b * ((p : ℤ) ^ k * t)) := by
  obtain ⟨q, hq⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add b ((p : ℤ) ^ k * t)
  rw [Int.modEq_iff_dvd, ← hq]
  refine ⟨-(q * (p : ℤ) ^ (k - 1) * t ^ 2), ?_⟩
  have hpow : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  simp only [mul_pow]
  rw [hpow]
  ring

/-- A factor nonzero modulo a prime can be cancelled from prime divisibility. -/
public lemma prime_dvd_of_dvd_mul_left {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (h : (p : ℤ) ∣ u * v) : (p : ℤ) ∣ v := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (hpz.dvd_mul.mp h).resolve_left hu

/-- Polynomial evaluation preserves integer congruence. -/
public lemma eval_modEq {f : Polynomial ℤ} {n x y : ℤ} (h : x ≡ y [ZMOD n]) :
    f.eval x ≡ f.eval y [ZMOD n] := by
  rw [Int.modEq_iff_dvd]
  exact h.dvd.trans (Polynomial.sub_dvd_eval_sub y x f)

/-- Solve one linear correction digit modulo a prime. -/
public lemma exists_correction_digit {p : ℕ} (hp : p.Prime) (s d : ℤ)
    (hd : ¬ (p : ℤ) ∣ d) :
    ∃ t : ℤ, (p : ℤ) ∣ s + d * t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdz : (d : ZMod p) ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hd
  let u : ZMod p := -(s : ZMod p) / (d : ZMod p)
  let t : ℤ := (u.val : ℤ)
  refine ⟨t, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ht : (t : ZMod p) = u := by
    simp [t, u]
  rw [Int.cast_add, Int.cast_mul, ht]
  simp only [u, div_eq_mul_inv, neg_mul]
  rw [mul_neg]
  have hmul : (d : ZMod p) * ((s : ZMod p) * (d : ZMod p)⁻¹) = (s : ZMod p) := by
    calc
      (d : ZMod p) * ((s : ZMod p) * (d : ZMod p)⁻¹) =
          (s : ZMod p) * ((d : ZMod p) * (d : ZMod p)⁻¹) := by ring
      _ = (s : ZMod p) := by rw [mul_inv_cancel₀ hdz, mul_one]
  rw [hmul, add_neg_cancel]

/-- The correction digit is unique modulo the prime. -/
public lemma correction_digit_unique {p : ℕ} (hp : p.Prime) (s d t u : ℤ)
    (hd : ¬ (p : ℤ) ∣ d)
    (ht : (p : ℤ) ∣ s + d * t) (hu : (p : ℤ) ∣ s + d * u) :
    (p : ℤ) ∣ u - t := by
  apply prime_dvd_of_dvd_mul_left hp hd
  have := Int.dvd_sub hu ht
  have hdiff : (s + d * u) - (s + d * t) = d * (u - t) := by ring
  rw [hdiff] at this
  exact this

/-- Finite integer Hensel lifting with uniqueness in the original residue class. -/
public theorem hensel_organ : HenselClaim := by
  apply henselClaim_iff.mpr
  intro p f a hp hfa hda k hk
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        refine ⟨a, by simpa, by simp, ?_⟩
        intro c _ hca
        simpa using hca
      · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        obtain ⟨b, hfb, hba, hub⟩ := ih hkpos
        obtain ⟨s, hs⟩ := hfb
        have hmod_ba : b ≡ a [ZMOD (p : ℤ)] := by
          exact (Int.modEq_iff_dvd.mpr hba).symm
        have hmod_deriv : f.derivative.eval b ≡ f.derivative.eval a [ZMOD (p : ℤ)] :=
          eval_modEq hmod_ba
        have hdb : ¬ (p : ℤ) ∣ f.derivative.eval b := by
          intro h
          exact hda (hmod_deriv.dvd_iff.mp h)
        obtain ⟨t, ht⟩ := exists_correction_digit hp s (f.derivative.eval b) hdb
        let b' : ℤ := b + (p : ℤ) ^ k * t
        refine ⟨b', ?_, ?_, ?_⟩
        · have hlin := eval_add_pow_mul_modEq f b t p k hkpos
          have hrhs : (p : ℤ) ^ (k + 1) ∣
              f.eval b + f.derivative.eval b * ((p : ℤ) ^ k * t) := by
            rcases ht with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            rw [hs, pow_succ]
            calc
              (p : ℤ) ^ k * s + f.derivative.eval b * ((p : ℤ) ^ k * t) =
                  (p : ℤ) ^ k * (s + f.derivative.eval b * t) := by ring
              _ = (p : ℤ) ^ k * ((p : ℤ) * r) := by rw [hr]
              _ = (p : ℤ) ^ k * (p : ℤ) * r := by ring
          exact hlin.dvd_iff.mpr hrhs
        · rw [show b' - a = (b - a) + (p : ℤ) ^ k * t by simp [b']; ring]
          exact Int.dvd_add hba
            (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) hk0) t)
        · intro c hfc hca
          have hfc_k : (p : ℤ) ^ k ∣ f.eval c :=
            (pow_dvd_pow (p : ℤ) (Nat.le_succ k)).trans hfc
          obtain ⟨u, hu⟩ := hub c hfc_k hca
          have hc_eq : c = b + (p : ℤ) ^ k * u := by
            linarith
          have hlin_u := eval_add_pow_mul_modEq f b u p k hkpos
          rw [hc_eq] at hfc
          have hrhs_u : (p : ℤ) ^ (k + 1) ∣
              f.eval b + f.derivative.eval b * ((p : ℤ) ^ k * u) :=
            hlin_u.dvd_iff.mp hfc
          have hcancel : (p : ℤ) ∣ s + f.derivative.eval b * u := by
            have heq :
                f.eval b + f.derivative.eval b * ((p : ℤ) ^ k * u) =
                  (p : ℤ) ^ k * (s + f.derivative.eval b * u) := by
              rw [hs]
              ring
            have hmul : (p : ℤ) ^ k * (p : ℤ) ∣
                (p : ℤ) ^ k * (s + f.derivative.eval b * u) := by
              rw [← heq]
              simpa [pow_succ, mul_comm] using hrhs_u
            exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero k (mod_cast hp.ne_zero)) hmul
          have hut : (p : ℤ) ∣ u - t :=
            correction_digit_unique hp s (f.derivative.eval b) t u hdb ht hcancel
          rcases hut with ⟨v, hv⟩
          refine ⟨v, ?_⟩
          rw [hc_eq]
          simp only [b']
          calc
            b + (p : ℤ) ^ k * u - (b + (p : ℤ) ^ k * t) =
                (p : ℤ) ^ k * (u - t) := by ring
            _ = (p : ℤ) ^ k * ((p : ℤ) * v) := by rw [hv]
            _ = (p : ℤ) ^ (k + 1) * v := by rw [pow_succ]; ring

end Concordia

