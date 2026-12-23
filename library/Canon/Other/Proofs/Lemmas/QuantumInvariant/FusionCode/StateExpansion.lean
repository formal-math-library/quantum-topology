import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Object
import Canon.Other.Proofs.Lemmas.Category.Center.TensorObject
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.LineMoves

/-!
# Words on lines of induced objects, over states

The underlying object of a line of induced objects is the sum, over a state at each place, of the
products of the summands. At a crossing only the state of the strand whose half-braiding is used
changes. So the underlying morphism of a word is the sum, over a new state at each letter, of the
composites of the blocks of the induced half-braidings.

## Main definitions

* `Canon.InducedLine.stateStep`, `Canon.InducedLine.stateTop`: how a word moves states.
* `Canon.InducedLine.stateMove`, `Canon.InducedLine.stateMoves`: the blocks as moves of lines.

## Main results

* `Canon.InducedLine.lineIncl_comp_act`
* `Canon.InducedLine.sum_lineProj_comp_lineIncl`, `Canon.InducedLine.lineIncl_comp_lineProj`
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.InducedLine

open BraidLine DrinfeldCenter
open SlicedTangle (swapAt)

universe w v u x

variable {ι : Type w}

/-- The states of a line after a crossing at a place at which the strand over, from the lower left
when `o` holds, gets the state `j`. -/
def stateStep : ℕ → Bool → ι → (ℕ → ι) → ℕ → ι
  | 0, o, j, P, 0 => bif o then P 1 else j
  | 0, o, j, P, 1 => bif o then j else P 0
  | 0, _, _, P, q + 2 => P (q + 2)
  | _ + 1, _, _, P, 0 => P 0
  | i + 1, o, j, P, q + 1 => stateStep i o j (fun x => P (x + 1)) q

/-- The states above a word that gives the new states `j`. -/
def stateTop : ∀ v : List (ℕ × Bool), (ℕ → ι) → (Fin v.length → ι) → ℕ → ι
  | [], P, _ => P
  | x :: v, P, j => stateTop v (stateStep x.1 x.2 (j 0) P) (Fin.tail j)

/-- States at the places below `n`, as states at all places. -/
def extend (i₀ : ι) : ∀ {n : ℕ}, (Fin n → ι) → ℕ → ι
  | 0, _, _ => i₀
  | _ + 1, P, 0 => P 0
  | _ + 1, P, q + 1 => extend i₀ (Fin.tail P) q

/-- The extension agrees with the states at the places below `n`. -/
theorem extend_apply (i₀ : ι) : ∀ {n : ℕ} (P : Fin n → ι) (q : Fin n), extend i₀ P q = P q
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, P, ⟨q + 1, h⟩ => extend_apply i₀ (Fin.tail P) ⟨q, Nat.lt_of_succ_lt_succ h⟩

/-- A line of labels with the states of its places. -/
def mark {α : Type x} : List α → (ℕ → ι) → List (α × ι)
  | [], _ => []
  | a :: L, P => (a, P 0) :: mark L fun q => P (q + 1)

variable {α : Type x}

/-- Marked lines see only the states of their places. -/
theorem mark_congr : ∀ {L : List α} {P Q : ℕ → ι}, (∀ q < L.length, P q = Q q) →
    mark L P = mark L Q
  | [], _, _, _ => rfl
  | a :: L, P, Q, h => by
    rw [mark, mark, h 0 (Nat.succ_pos _), mark_congr fun q hq => h (q + 1) (Nat.succ_lt_succ hq)]

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s)
  (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : α → C)

variable (s) in
/-- The object of a label with a state. -/
abbrev stateObj (x : α × ι) : C := inductionSummand (X x.1) s x.2

/-- The move of a crossing at a place: the strand over gets the state `j`, by a block of its
induced half-braiding. -/
noncomputable def stateMove : ℕ × Bool → ι → LineMove (stateObj s X)
  | (i, true), j => ⟨i, fun x => (x.1, j), id,
      fun x y => inductionBlock h (X x.1) (stateObj s X y) x.2 j⟩
  | (i, false), j => ⟨i, id, fun y => (y.1, j),
      fun x y => inductionBlockInv h ψ δ (X y.1) (stateObj s X x) y.2 j⟩

/-- The moves of a word that gives the new states `j`. -/
noncomputable def stateMoves : ∀ v : List (ℕ × Bool), (Fin v.length → ι) →
    List (LineMove (stateObj s X))
  | [], _ => []
  | x :: v, j => stateMove h ψ δ X x (j 0) :: stateMoves v (Fin.tail j)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- There is one move for each letter. -/
theorem length_stateMoves : ∀ (v : List (ℕ × Bool)) (j : Fin v.length → ι),
    (stateMoves h ψ δ X v j).length = v.length
  | [], _ => rfl
  | _ :: v, j => congrArg (· + 1) (length_stateMoves v (Fin.tail j))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The move of a letter. -/
theorem getElem_stateMoves : ∀ (v : List (ℕ × Bool)) (j : Fin v.length → ι) (i : ℕ)
    (hi : i < (stateMoves h ψ δ X v j).length),
    (stateMoves h ψ δ X v j)[i] =
      stateMove h ψ δ X (v[i]'(length_stateMoves h ψ δ X v j ▸ hi))
        (j ⟨i, length_stateMoves h ψ δ X v j ▸ hi⟩)
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: v, j, i + 1, hi =>
    getElem_stateMoves v (Fin.tail j) i (Nat.lt_of_succ_lt_succ hi)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A move changes the states of a marked line as `stateStep` does. -/
theorem exchange_mark : ∀ (L : List α) (i : ℕ) (o : Bool) (P : ℕ → ι) (j : ι), i + 1 < L.length →
    LineMove.exchange (stateMove h ψ δ X (i, o) j).fromLeft
        (stateMove h ψ δ X (i, o) j).fromRight (mark L P) (stateMove h ψ δ X (i, o) j).pos =
      mark (swapAt L i) (stateStep i o j P)
  | [], _, _, _, _, hi => absurd hi (by simp)
  | [_], 0, _, _, _, hi => absurd hi (by simp)
  | _ :: _ :: _, 0, true, _, _, _ => rfl
  | _ :: _ :: _, 0, false, _, _, _ => rfl
  | a :: L, i + 1, o, P, j, hi => by
    have ih := exchange_mark L i o (fun q => P (q + 1)) j (by simpa using hi)
    cases o <;> exact congrArg ((a, P 0) :: ·) ih

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The moves of a word change the states of a marked line as `stateTop` does. -/
theorem top_mark : ∀ (L : List α) (v : List (ℕ × Bool)), (∀ x ∈ v, x.1 + 1 < L.length) →
    ∀ (P : ℕ → ι) (j : Fin v.length → ι),
      LineMove.top (mark L P) (stateMoves h ψ δ X v j) = mark (top L v) (stateTop v P j)
  | _, [], _, _, _ => rfl
  | L, x :: v, hv, P, j => (congrArg (LineMove.top · (stateMoves h ψ δ X v (Fin.tail j)))
      (exchange_mark h ψ δ X L x.1 x.2 P (j 0) (hv x List.mem_cons_self))).trans
    (top_mark (swapAt L x.1) v (by simpa using fun y hy => hv y (List.mem_cons_of_mem _ hy)) _ _)

variable [HasFiniteBiproducts C] (h1 : 𝟙 (𝟙_ C) ≠ 0)
  (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0)

/-- The induced objects of a family. -/
noncomputable abbrev inducedObj (a : α) : DrinfeldCenter C :=
  inductionObj h ψ δ (X a) h1 hδ hδ0

/-- The product of the summands of given states inside a line of induced objects. -/
noncomputable def lineIncl : ∀ (L : List α) (P : ℕ → ι),
    tensorList (stateObj s X) (mark L P) ⟶ (tensorList (inducedObj h ψ δ X h1 hδ hδ0) L).1
  | [], _ => 𝟙 (𝟙_ C)
  | a :: L, P => biproduct.ι (fun i => inductionSummand (X a) s i) (P 0) ⊗ₘ
      lineIncl L fun q => P (q + 1)

/-- The projection of a line of induced objects to the summands of given states. -/
noncomputable def lineProj : ∀ (L : List α) (P : ℕ → ι),
    (tensorList (inducedObj h ψ δ X h1 hδ hδ0) L).1 ⟶ tensorList (stateObj s X) (mark L P)
  | [], _ => 𝟙 (𝟙_ C)
  | a :: L, P => biproduct.π (fun i => inductionSummand (X a) s i) (P 0) ⊗ₘ
      lineProj L fun q => P (q + 1)

omit [HasFiniteBiproducts C] [RightRigidCategory C] in
/-- Two neighbours inside a line, crossed, with the crossing over states. -/
private theorem tensor_cross_eq_sum {A A' B B' F' G' R R' : C} {J : Type*} [Fintype J]
    (a : A ⟶ A') (b : B ⟶ B') (r : R ⟶ R') (m : A' ⊗ B' ⟶ F' ⊗ G') {F G : J → C}
    (c : ∀ j, A ⊗ B ⟶ F j ⊗ G j) (f : ∀ j, F j ⟶ F') (g : ∀ j, G j ⟶ G')
    (hm : (a ⊗ₘ b) ≫ m = ∑ j, c j ≫ (f j ⊗ₘ g j)) :
    (a ⊗ₘ b ⊗ₘ r) ≫ (α_ A' B' R').inv ≫ m ▷ R' ≫ (α_ F' G' R').hom =
      ∑ j, ((α_ A B R).inv ≫ c j ▷ R ≫ (α_ _ _ _).hom) ≫ (f j ⊗ₘ g j ⊗ₘ r) := by
  rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hm,
    Category.comp_id, sum_tensor]
  simp only [Category.assoc, ← associator_naturality, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The half-braiding of an induced object, from a state. -/
theorem ι_comp_inductionObj_β (Y : C) (i : ι) (U : C) :
    biproduct.ι (fun l => inductionSummand Y s l) i ▷ U ≫
      ((inductionObj h ψ δ Y h1 hδ hδ0).2.β U).hom =
      ∑ j, inductionBlock h Y U i j ≫ U ◁ biproduct.ι (fun l => inductionSummand Y s l) j := by
  show _ ≫ (∑ l, ∑ j, biproduct.π (fun l => inductionSummand Y s l) l ▷ U ≫
    inductionBlock h Y U l j ≫ U ◁ biproduct.ι (fun l => inductionSummand Y s l) j) = _
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · simp [← comp_whiskerRight_assoc]
  · intro l _ hl
    simp [← comp_whiskerRight_assoc, biproduct.ι_π_ne _ hl.symm]
  · simp

/-- The inverse half-braiding of an induced object, from a state. -/
theorem ι_comp_inductionObj_β_inv (Y : C) (i : ι) (U : C) :
    U ◁ biproduct.ι (fun l => inductionSummand Y s l) i ≫
      ((inductionObj h ψ δ Y h1 hδ hδ0).2.β U).inv =
      ∑ j, inductionBlockInv h ψ δ Y U i j ≫
        biproduct.ι (fun l => inductionSummand Y s l) j ▷ U := by
  show _ ≫ (∑ l, ∑ j, U ◁ biproduct.π (fun l => inductionSummand Y s l) l ≫
    inductionBlockInv h ψ δ Y U l j ≫ biproduct.ι (fun l => inductionSummand Y s l) j ▷ U) = _
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  · intro l _ hl
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hl.symm]
  · simp

/-- The over crossing of two induced objects, from given states. -/
private theorem tensor_ι_comp_braiding (a b : α) (i i' : ι) :
    (biproduct.ι (fun l => inductionSummand (X a) s l) i ⊗ₘ
        biproduct.ι (fun l => inductionSummand (X b) s l) i') ≫
      (β_ (inducedObj h ψ δ X h1 hδ hδ0 a) (inducedObj h ψ δ X h1 hδ hδ0 b)).hom.f =
      ∑ j, inductionBlock h (X a) (stateObj s X (b, i')) i j ≫
        (biproduct.ι (fun l => inductionSummand (X b) s l) i' ⊗ₘ
          biproduct.ι (fun l => inductionSummand (X a) s l) j) := by
  have hnat := (inductionObj h ψ δ (X a) h1 hδ hδ0).2.naturality
    (biproduct.ι (fun l => inductionSummand (X b) s l) i')
  rw [DrinfeldCenter.braiding_hom_f, tensorHom_def]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (ι_comp_inductionObj_β h ψ δ h1 hδ hδ0 (X a) i (stateObj s X (b, i')))).trans ?_)
  refine (Preadditive.sum_comp ..).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_def' _ _).symm)

/-- The under crossing of two induced objects, from given states. -/
private theorem tensor_ι_comp_braiding_inv (a b : α) (i i' : ι) :
    (biproduct.ι (fun l => inductionSummand (X a) s l) i ⊗ₘ
        biproduct.ι (fun l => inductionSummand (X b) s l) i') ≫
      (β_ (inducedObj h ψ δ X h1 hδ hδ0 b) (inducedObj h ψ δ X h1 hδ hδ0 a)).inv.f =
      ∑ j, inductionBlockInv h ψ δ (X b) (stateObj s X (a, i)) i' j ≫
        (biproduct.ι (fun l => inductionSummand (X b) s l) j ⊗ₘ
          biproduct.ι (fun l => inductionSummand (X a) s l) i) := by
  let B := inductionObj h ψ δ (X b) h1 hδ hδ0
  have hinv : (β_ (inducedObj h ψ δ X h1 hδ hδ0 b) (inducedObj h ψ δ X h1 hδ hδ0 a)).inv.f =
      (B.2.β (inducedObj h ψ δ X h1 hδ hδ0 a).1).inv :=
    (cancel_epi (B.2.β (inducedObj h ψ δ X h1 hδ hδ0 a).1).hom).1
      ((congrArg (·.f) (β_ (inducedObj h ψ δ X h1 hδ hδ0 b)
        (inducedObj h ψ δ X h1 hδ hδ0 a)).hom_inv_id).trans (Iso.hom_inv_id _).symm)
  have hnat : biproduct.ι (fun l => inductionSummand (X a) s l) i ▷ B.1 ≫
      (B.2.β (inductionCarrier s (X a))).inv =
      (B.2.β (stateObj s X (a, i))).inv ≫ B.1 ◁ biproduct.ι _ i :=
    β_inv_naturality B (biproduct.ι (fun l => inductionSummand (X a) s l) i)
  rw [hinv, tensorHom_def']
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (ι_comp_inductionObj_β_inv h ψ δ h1 hδ hδ0 (X b) i' (stateObj s X (a, i)))).trans ?_)
  refine (Preadditive.sum_comp ..).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_def _ _).symm)

/-- A crossing of induced objects, from given states, is the sum of its blocks. -/
theorem lineIncl_comp_cross : ∀ (L : List α) (i : ℕ) (o : Bool) (P : ℕ → ι) (hi : i + 1 < L.length),
    lineIncl h ψ δ X h1 hδ hδ0 L P ≫ (cross (inducedObj h ψ δ X h1 hδ hδ0) L i o).f =
      ∑ j, (LineMove.exchangeHom (stateMove h ψ δ X (i, o) j).fromLeft
            (stateMove h ψ δ X (i, o) j).fromRight (stateMove h ψ δ X (i, o) j).hom (mark L P)
            (stateMove h ψ δ X (i, o) j).pos ≫
          eqToHom (congrArg (tensorList (stateObj s X)) (exchange_mark h ψ δ X L i o P j hi))) ≫
        lineIncl h ψ δ X h1 hδ hδ0 (swapAt L i) (stateStep i o j P)
  | [], _, _, _, hi => absurd hi (by simp)
  | [_], 0, _, _, hi => absurd hi (by simp)
  | a :: b :: L, 0, true, P, _ => by
    have := tensor_cross_eq_sum (biproduct.ι (fun l => inductionSummand (X a) s l) (P 0))
      (biproduct.ι (fun l => inductionSummand (X b) s l) (P 1))
      (lineIncl h ψ δ X h1 hδ hδ0 L fun q => P (q + 1 + 1))
      (β_ (inducedObj h ψ δ X h1 hδ hδ0 a) (inducedObj h ψ δ X h1 hδ hδ0 b)).hom.f
      (fun j => inductionBlock h (X a) (stateObj s X (b, P 1)) (P 0) j) _ _
      (tensor_ι_comp_braiding h ψ δ X h1 hδ hδ0 a b (P 0) (P 1))
    refine ((congrArg (lineIncl h ψ δ X h1 hδ hδ0 (a :: b :: L) P ≫ ·) ?_).trans this).trans
      (Finset.sum_congr rfl fun j _ => congrArg (· ≫ _) (Category.comp_id _).symm)
    simp only [cross, overUnder]
    erw [DrinfeldCenter.comp_f, DrinfeldCenter.comp_f, DrinfeldCenter.associator_inv_f,
      DrinfeldCenter.associator_hom_f, DrinfeldCenter.whiskerRight_f]
    rfl
  | a :: b :: L, 0, false, P, _ => by
    have := tensor_cross_eq_sum (biproduct.ι (fun l => inductionSummand (X a) s l) (P 0))
      (biproduct.ι (fun l => inductionSummand (X b) s l) (P 1))
      (lineIncl h ψ δ X h1 hδ hδ0 L fun q => P (q + 1 + 1))
      (β_ (inducedObj h ψ δ X h1 hδ hδ0 b) (inducedObj h ψ δ X h1 hδ hδ0 a)).inv.f
      (fun j => inductionBlockInv h ψ δ (X b) (stateObj s X (a, P 0)) (P 1) j) _ _
      (tensor_ι_comp_braiding_inv h ψ δ X h1 hδ hδ0 a b (P 0) (P 1))
    refine ((congrArg (lineIncl h ψ δ X h1 hδ hδ0 (a :: b :: L) P ≫ ·) ?_).trans this).trans
      (Finset.sum_congr rfl fun j _ => congrArg (· ≫ _) (Category.comp_id _).symm)
    simp only [cross, overUnder]
    erw [DrinfeldCenter.comp_f, DrinfeldCenter.comp_f, DrinfeldCenter.associator_inv_f,
      DrinfeldCenter.associator_hom_f, DrinfeldCenter.whiskerRight_f]
    rfl
  | a :: L, i + 1, o, P, hi => by
    have ih := lineIncl_comp_cross L i o (fun q => P (q + 1)) (by simpa using hi)
    show (_ ⊗ₘ lineIncl h ψ δ X h1 hδ hδ0 L _) ≫
      (inducedObj h ψ δ X h1 hδ hδ0 a).1 ◁ (cross (inducedObj h ψ δ X h1 hδ hδ0) L i o).f = _
    refine (congrArg (_ ≫ ·) (id_tensorHom _ _).symm).trans
      ((tensorHom_comp_tensorHom _ _ _ _).trans ?_)
    refine (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _) ih).trans ((tensor_sum _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have key : ∀ {Y A R M N N' : C} (f : Y ⟶ A) (e : N = N') (m : M ⟶ N) (g : N' ⟶ R),
        (f ⊗ₘ ((m ≫ eqToHom e) ≫ g)) = (Y ◁ m ≫ eqToHom (congrArg (Y ⊗ ·) e)) ≫ (f ⊗ₘ g) := by
      intro Y A R M N N' f e m g
      subst e
      simp [← id_tensorHom]
    cases o <;> exact key _ _ _ _

/-- **A word on a line of induced objects, from given states, is the sum over new states at its
letters of the composites of its blocks.** -/
theorem lineIncl_comp_act : ∀ (L : List α) (v : List (ℕ × Bool)),
    ∀ (hv : ∀ x ∈ v, x.1 + 1 < L.length) (P : ℕ → ι),
    lineIncl h ψ δ X h1 hδ hδ0 L P ≫ (act (inducedObj h ψ δ X h1 hδ hδ0) L v).f =
      ∑ j : Fin v.length → ι, (LineMove.act (mark L P) (stateMoves h ψ δ X v j) ≫
          eqToHom (congrArg (tensorList (stateObj s X)) (top_mark h ψ δ X L v hv P j))) ≫
        lineIncl h ψ δ X h1 hδ hδ0 (top L v) (stateTop v P j)
  | L, [], hv, P => by
    have : Subsingleton (Fin ([] : List (ℕ × Bool)).length → ι) :=
      inferInstanceAs (Subsingleton (Fin 0 → ι))
    refine ((Category.comp_id _).trans ((congrArg (· ≫ _) (Category.comp_id _)).trans
      (Category.id_comp _)).symm).trans
      (Fintype.sum_subsingleton (fun j : Fin ([] : List (ℕ × Bool)).length → ι =>
        (LineMove.act (mark L P) (stateMoves h ψ δ X [] j) ≫
            eqToHom (congrArg (tensorList (stateObj s X)) (top_mark h ψ δ X L [] hv P j))) ≫
          lineIncl h ψ δ X h1 hδ hδ0 (top L []) (stateTop [] P j)) Fin.elim0).symm
  | L, x :: v, hv, P => by
    show _ ≫ (cross (inducedObj h ψ δ X h1 hδ hδ0) L x.1 x.2).f ≫
      (act (inducedObj h ψ δ X h1 hδ hδ0) (swapAt L x.1) v).f = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (lineIncl_comp_cross h ψ δ X h1 hδ hδ0 L x.1 x.2 P (hv x List.mem_cons_self))).trans ?_)
    refine (Preadditive.sum_comp ..).trans (Eq.trans ?_
      ((Fintype.sum_prod_type _).symm.trans
        ((Fin.consEquiv fun _ : Fin (v.length + 1) => ι).sum_comp _)))
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lineIncl_comp_act (swapAt L x.1) v
      (by simpa using fun y hy => hv y (List.mem_cons_of_mem _ hy)) _)).trans
        ((Preadditive.comp_sum ..).trans ?_))
    refine Finset.sum_congr rfl fun j' _ => ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    have key : ∀ {M M' : List (α × ι)} (e : M = M') (w : List (LineMove (stateObj s X)))
        {N : List (α × ι)} (e' : LineMove.top M' w = N) {A : C}
        (g : A ⟶ tensorList (stateObj s X) M),
        (g ≫ eqToHom (congrArg (tensorList (stateObj s X)) e)) ≫ LineMove.act M' w ≫
            eqToHom (congrArg (tensorList (stateObj s X)) e') =
          (g ≫ LineMove.act M w) ≫ eqToHom (congrArg (tensorList (stateObj s X))
            ((congrArg (LineMove.top · w) e).trans e')) := by
      intro M M' e w N e' A g
      subst e
      simp
    exact key (exchange_mark h ψ δ X L x.1 x.2 P j (hv x List.mem_cons_self))
      (stateMoves h ψ δ X v j') (top_mark h ψ δ X (swapAt L x.1) v
        (by simpa using fun y hy => hv y (List.mem_cons_of_mem _ hy)) _ j') _

/-- The states decompose a line of induced objects. -/
theorem sum_lineProj_comp_lineIncl (i₀ : ι) : ∀ L : List α,
    ∑ P : Fin L.length → ι, lineProj h ψ δ X h1 hδ hδ0 L (extend i₀ P) ≫
      lineIncl h ψ δ X h1 hδ hδ0 L (extend i₀ P) =
      𝟙 (tensorList (inducedObj h ψ δ X h1 hδ hδ0) L).1
  | [] => by
    have : Subsingleton (Fin ([] : List α).length → ι) :=
      inferInstanceAs (Subsingleton (Fin 0 → ι))
    exact (Fintype.sum_subsingleton _ Fin.elim0).trans (Category.comp_id _)
  | a :: L => by
    refine ((Fin.consEquiv fun _ : Fin (L.length + 1) => ι).sum_comp _).symm.trans
      ((Fintype.sum_prod_type _).trans ?_)
    show ∑ i, ∑ P : Fin L.length → ι, (biproduct.π _ i ⊗ₘ _) ≫ (biproduct.ι _ i ⊗ₘ _) = _
    have hs := sum_lineProj_comp_lineIncl i₀ L
    calc
      _ = ∑ i, ∑ P : Fin L.length → ι,
          (biproduct.π (fun l => inductionSummand (X a) s l) i ≫
              biproduct.ι (fun l => inductionSummand (X a) s l) i) ⊗ₘ
            (lineProj h ψ δ X h1 hδ hδ0 L (extend i₀ P) ≫
              lineIncl h ψ δ X h1 hδ hδ0 L (extend i₀ P)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun P _ =>
          tensorHom_comp_tensorHom _ _ _ _
      _ = _ := by
        simp only [← tensor_sum, hs, ← sum_tensor, DrinfeldCenter.total_biproduct, id_tensorHom_id]
        rfl

open Classical in
/-- Inclusion at states followed by projection at states: the identity when they agree, and
nothing otherwise. -/
theorem lineIncl_comp_lineProj : ∀ (L : List α) (P Q : ℕ → ι),
    lineIncl h ψ δ X h1 hδ hδ0 L P ≫ lineProj h ψ δ X h1 hδ hδ0 L Q =
      if hPQ : ∀ q < L.length, P q = Q q then
        eqToHom (congrArg (tensorList (stateObj s X)) (mark_congr hPQ)) else 0
  | [], P, Q => by
    rw [dif_pos fun q hq => absurd hq (by simp)]
    exact Category.comp_id _
  | a :: L, P, Q => by
    show (biproduct.ι _ (P 0) ⊗ₘ _) ≫ (biproduct.π _ (Q 0) ⊗ₘ _) = _
    rw [tensorHom_comp_tensorHom, lineIncl_comp_lineProj L]
    by_cases h₀ : P 0 = Q 0
    · by_cases hL : ∀ q < L.length, P (q + 1) = Q (q + 1)
      · rw [dif_pos hL, dif_pos fun q hq => ?_]
        · have key : ∀ {i i' : ι} (hi : i = i') {M M' : List (α × ι)} (hM : M = M'),
              (biproduct.ι (fun l => inductionSummand (X a) s l) i ≫
                  biproduct.π (fun l => inductionSummand (X a) s l) i') ⊗ₘ
                eqToHom (congrArg (tensorList (stateObj s X)) hM) =
                eqToHom (congrArg (tensorList (stateObj s X))
                  (show (a, i) :: M = (a, i') :: M' by rw [hi, hM])) := by
            intro i i' hi M M' hM
            subst hi hM
            simp
            rfl
          exact key h₀ (mark_congr hL)
        · cases q with
          | zero => exact h₀
          | succ q => exact hL q (Nat.lt_of_succ_lt_succ hq)
      · rw [dif_neg hL, dif_neg fun hPQ => hL fun q hq => hPQ (q + 1) (Nat.succ_lt_succ hq)]
        simp [tensorHom_def]
        rfl
    · rw [biproduct.ι_π_ne _ h₀, dif_neg (show ¬∀ q < (a :: L).length, P q = Q q from
        fun hPQ => h₀ (hPQ 0 (Nat.succ_pos L.length)))]
      simp [tensorHom_def]
      rfl

end Canon.InducedLine
