import Mathlib.Data.Fin.SuccPred

/-- The coordinates of the simplex equation are the edges on `n + 1` vertices. -/
def BardakovSimplex.Edge (n : Nat) :=
  { edge : Fin (n + 1) × Fin (n + 1) // edge.1 < edge.2 }

/-- At vertex `v`, the other endpoints occur in increasing order. -/
def BardakovSimplex.edgeAt {n : Nat} (v : Fin (n + 1)) (slot : Fin n) :
    BardakovSimplex.Edge n :=
  if h : slot.castSucc < v then
    ⟨(slot.castSucc, v), h⟩
  else
    ⟨(v, slot.succ), by
      have hv : v.val ≤ slot.val := Nat.le_of_not_gt h
      exact Nat.lt_succ_of_le hv⟩

/-- Apply `R` to the row at vertex `v`, leaving all other coordinates alone. -/
def BardakovSimplex.lift {X : Type} {n : Nat}
    (R : (Fin n → X) → Fin n → X) (v : Fin (n + 1))
    (x : BardakovSimplex.Edge n → X) (e : BardakovSimplex.Edge n) : X :=
  match (List.finRange n).find? (fun i => decide ((BardakovSimplex.edgeAt v i).val = e.val)) with
  | none => x e
  | some i => R (fun j => x (BardakovSimplex.edgeAt v j)) i

/-- Compose the lifted maps in the two orders of the simplex equation. -/
def BardakovSimplex.IsSolution {X : Type} {n : Nat}
    (R : (Fin n → X) → Fin n → X) : Prop :=
  ∀ x : BardakovSimplex.Edge n → X,
    (List.finRange (n + 1)).foldr (BardakovSimplex.lift R) x =
      (List.finRange (n + 1)).reverse.foldr (BardakovSimplex.lift R) x

/-- A direct product acts on the initial and final blocks separately. -/
def BardakovSimplex.blockProduct {X : Type} {a b : Nat}
    (A : (Fin a → X) → Fin a → X) (B : (Fin b → X) → Fin b → X)
    (x : Fin (a + b) → X) : Fin (a + b) → X :=
  Fin.addCases (A (x ∘ Fin.castAdd b)) (B (x ∘ Fin.natAdd a))

def BardakovSimplex.IsIndecomposable {X : Type} {n : Nat}
    (R : (Fin n → X) → Fin n → X) : Prop :=
  ¬ ∃ (a b : Nat) (h : a + b = n)
      (A : (Fin a → X) → Fin a → X) (B : (Fin b → X) → Fin b → X),
    0 < a ∧ 0 < b ∧ BardakovSimplex.IsSolution A ∧ BardakovSimplex.IsSolution B ∧
      ∀ x i, R x (Fin.cast h i) = BardakovSimplex.blockProduct A B (x ∘ Fin.cast h) i

/-- Compare with the coordinate map specified in arity `m`. -/
def BardakovSimplex.IsCoordinateMap {X : Type} {m n : Nat} (h : m = n)
    (R : (Fin n → X) → Fin n → X) (s : Fin m → Fin m) : Prop :=
  ∀ (x : Fin n → X) (i : Fin m), R x (Fin.cast h i) = x (Fin.cast h (s i))

/-- The five maps in arXiv:2206.08906v1, Example 4.12. -/
def BardakovSimplex.IsListed {X : Type} {n : Nat}
    (R : (Fin n → X) → Fin n → X) : Prop :=
  (∃ h : 1 = n, BardakovSimplex.IsCoordinateMap h R id) ∨
  (∃ h : 2 = n, BardakovSimplex.IsCoordinateMap h R Fin.rev ∨
    BardakovSimplex.IsCoordinateMap h R (fun _ => 0) ∨
    BardakovSimplex.IsCoordinateMap h R (fun _ => 1)) ∨
  (∃ h : 3 = n, BardakovSimplex.IsCoordinateMap h R (fun _ => 1))

/-- Bardakov et al., arXiv:2206.08906v1, Question 4.15(1). -/
def wishpool_target_prop : Prop :=
  ∃ (X : Type) (n : Nat) (R : (Fin n → X) → Fin n → X),
    0 < n ∧ BardakovSimplex.IsSolution R ∧
    (∃ s : Fin n → Fin n, BardakovSimplex.IsCoordinateMap rfl R s) ∧
    BardakovSimplex.IsIndecomposable R ∧ ¬ BardakovSimplex.IsListed R
