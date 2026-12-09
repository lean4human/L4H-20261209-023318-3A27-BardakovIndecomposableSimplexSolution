import Target
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open BardakovSimplex

private def selector (i : Fin 3) : Fin 3 :=
  if i.val < 2 then 0 else 1

private def witness (x : Fin 3 → Bool) (i : Fin 3) : Bool :=
  x (selector i)

private theorem witness_is_solution : IsSolution witness := by
  intro x
  funext edge
  rcases edge with ⟨⟨a, b⟩, order⟩
  fin_cases a <;> fin_cases b <;> rfl

private theorem witness_is_indecomposable : IsIndecomposable witness := by
  rintro ⟨a, b, size, A, B, ha, hb, _, _, product⟩
  have cuts : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
  rcases cuts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let x (i : Fin 3) : Bool := decide (i.val = 0)
    have hx := product x (1 : Fin 3)
    have hz := product (fun _ => false) (1 : Fin 3)
    change true = B (x ∘ Fin.natAdd 1) 0 at hx
    change false = B (fun _ => false) 0 at hz
    have sameInput : x ∘ (Fin.natAdd 1 : Fin 2 → Fin 3) = (fun _ => false) := by
      funext i
      fin_cases i <;> rfl
    rw [sameInput, ← hz] at hx
    contradiction
  · let x (i : Fin 3) : Bool := decide (i.val = 1)
    have hx := product x (2 : Fin 3)
    have hz := product (fun _ => false) (2 : Fin 3)
    change true = B (x ∘ Fin.natAdd 2) 0 at hx
    change false = B (fun _ => false) 0 at hz
    have sameInput : x ∘ (Fin.natAdd 2 : Fin 1 → Fin 3) = (fun _ => false) := by
      funext i
      fin_cases i
      rfl
    rw [sameInput, ← hz] at hx
    contradiction

private theorem witness_is_unlisted : ¬ IsListed witness := by
  rintro (⟨size, _⟩ | ⟨size, _⟩ | ⟨_, projection⟩)
  · omega
  · omega
  · have h := projection (fun i => decide (i.val = 0)) 0
    change true = false at h
    contradiction

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨Bool, 3, witness, by decide, witness_is_solution,
    ⟨selector, fun _ _ => rfl⟩, witness_is_indecomposable, witness_is_unlisted⟩
