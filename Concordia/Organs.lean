module

public import Mathlib

open scoped BigOperators

namespace Concordia

public def CRTClaim : Prop :=
  ∀ (k : ℕ) (m a : Fin k → ℕ),
    (∀ i : Fin k, 0 < m i) →
    (∀ i j : Fin k, i ≠ j → Nat.Coprime (m i) (m j)) →
      ∃ x : ℕ, x < ∏ i : Fin k, m i ∧
        (∀ i : Fin k, Nat.ModEq (m i) x (a i)) ∧
        (∀ y : ℕ, (∀ i : Fin k, Nat.ModEq (m i) y (a i)) →
          Nat.ModEq (∏ i : Fin k, m i) y x)

public def HenselClaim : Prop :=
  ∀ (p : ℕ) (f : Polynomial ℤ) (a : ℤ),
    Nat.Prime p →
    (p : ℤ) ∣ f.eval a →
    ¬ (p : ℤ) ∣ (Polynomial.derivative f).eval a →
      ∀ k : ℕ, 1 ≤ k →
        ∃ b : ℤ, (p : ℤ) ^ k ∣ f.eval b ∧ (p : ℤ) ∣ (b - a) ∧
          ∀ c : ℤ, (p : ℤ) ^ k ∣ f.eval c → (p : ℤ) ∣ (c - a) →
            (p : ℤ) ^ k ∣ (c - b)

public theorem henselClaim_iff : HenselClaim ↔
    ∀ (p : ℕ) (f : Polynomial ℤ) (a : ℤ),
      Nat.Prime p →
      (p : ℤ) ∣ f.eval a →
      ¬ (p : ℤ) ∣ (Polynomial.derivative f).eval a →
        ∀ k : ℕ, 1 ≤ k →
          ∃ b : ℤ, (p : ℤ) ^ k ∣ f.eval b ∧ (p : ℤ) ∣ (b - a) ∧
            ∀ c : ℤ, (p : ℤ) ^ k ∣ f.eval c → (p : ℤ) ∣ (c - a) →
              (p : ℤ) ^ k ∣ (c - b) := by
  rfl

public def CyclicClaim : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    ∃ g : Fˣ, orderOf g = Fintype.card F - 1 ∧
      ∀ x : F, x ≠ 0 → ∃ n : ℕ, (g : F) ^ n = x

public def EulerClaim : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → ∀ a : ℤ,
    (a : ZMod p) ^ ((p - 1) / 2) = (legendreSym p a : ZMod p)

public def ReciprocityClaim : Prop :=
  ∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)],
    p ≠ 2 → q ≠ 2 → p ≠ q →
      legendreSym p q * legendreSym q p =
        (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2))

public theorem crt_organ : CRTClaim := by
  intro k m a hm hcop
  classical
  have co : (Finset.univ.toList).Pairwise
      (fun i j : Fin k => Nat.Coprime (m i) (m j)) :=
    (Finset.nodup_toList (Finset.univ : Finset (Fin k))).pairwise_of_forall_ne
      (fun i _ j _ hij => hcop i j hij)
  let x := Nat.chineseRemainderOfList a m Finset.univ.toList co
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa [x] using Nat.chineseRemainderOfList_lt_prod a m
      Finset.univ.toList co (fun i _ => (hm i).ne')
  · intro i
    exact x.property i (by simp)
  · intro y hy
    simpa using Nat.chineseRemainderOfList_modEq_unique a m
      (Finset.univ.toList) co
      (z := y) (fun i hi => hy i)

public theorem cyclic_organ : CyclicClaim := by
  intro F _ _
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  refine ⟨g, ?_, ?_⟩
  · calc
      orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_powers hg
      _ = Fintype.card Fˣ := Nat.card_eq_fintype_card
      _ = Fintype.card F - 1 := Fintype.card_units F
  · intro x hx
    rcases hg (Units.mk0 x hx) with ⟨n, hn⟩
    exact ⟨n, congrArg Units.val hn⟩

public theorem euler_organ : EulerClaim := by
  intro p _ hp a
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  have hexp : (p - 1) / 2 = p / 2 := by omega
  rw [hexp]
  exact (legendreSym.eq_pow p a).symm

public theorem reciprocity_organ : ReciprocityClaim := by
  intro p q _ _ hp hq hpq
  have hpo : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  have hqo : q % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hq
  have hpdiv : (p - 1) / 2 = p / 2 := by omega
  have hqdiv : (q - 1) / 2 = q / 2 := by omega
  rw [hpdiv, hqdiv, mul_comm (legendreSym p q)]
  exact legendreSym.quadratic_reciprocity hp hq hpq

end Concordia

