module

public import FormalConjectures.ErdosProblems.«963»
public import Selection963

/-! Equivalence with the exact upstream type. Only the types of the research declarations are used. -/

@[expose] public section

open Erdos963

namespace Campaign963

theorem of_positive (h : PositiveBound) : type_of% @erdos_963.parts.ii := by
  intro n _
  apply le_f
  rintro A rfl
  exact extract h A

theorem weaker (h : PositiveBound) : type_of% @erdos_963.variants.positive :=
  positive_floor h

theorem equivalence : (type_of% @erdos_963.parts.ii) ↔ PositiveBound := by
  refine ⟨fun h => positive_of_real ?_, of_positive⟩
  intro A
  by_cases hz : A.card = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [hz]⟩
  by_cases hl : Nat.log 2 A.card = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [hl]⟩
  by_contra! hno
  have hf : f A.card ≤ Nat.log 2 A.card - 1 := by
    refine f_le A rfl fun B hB hd => ?_
    have : ¬ Nat.log 2 A.card ≤ B.card := fun hs => hno B hB hs hd
    omega
  have := h A.card (by omega)
  omega

example : Nat.log 2 1 ≤ f 1 := by simp

end Campaign963

theorem Campaign963.part_ii_below_32 (n : ℕ) (_ : 1 ≤ n) (hn : n < 32) :
    Nat.log 2 n ≤ f n := by
  apply le_f
  rintro A rfl
  exact Campaign963.through_31 A hn

theorem Campaign963.part_ii_below_64 (n : ℕ) (_ : 1 ≤ n) (hn : n < 64) :
    Nat.log 2 n ≤ f n := by
  apply le_f
  rintro A rfl
  exact Campaign963.through_63 A hn

theorem Campaign963.part_ii_of_endpoint (h : Campaign963.EndpointChoice) :
    type_of% @erdos_963.parts.ii :=
  Campaign963.of_positive (Campaign963.real_iff_positive.mp (Campaign963.of_endpoint h))

theorem Campaign963.part_ii_of_slices {H : ℕ} (seed : Campaign963.Seed H)
    (top : ∀ h > H, Campaign963.UpperSlice h)
    {n : ℕ} (hn : 1 ≤ n) (hl : H+9 ≤ Nat.log 2 n) : Nat.log 2 n ≤ f n := by
  apply le_f
  rintro A rfl
  have hc := Nat.pow_log_le_self 2 (show A.card ≠ 0 by omega)
  cases he : Nat.log 2 A.card with
  | zero => omega
  | succ d => exact Campaign963.extract_at (Campaign963.select_of_slices seed top (by omega)) A (he ▸ hc)
