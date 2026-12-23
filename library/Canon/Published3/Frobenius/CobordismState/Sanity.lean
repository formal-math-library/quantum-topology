import Canon.Lemmas.BarNatan.IntervalGeneration
import Canon.Lemmas.Links3.Frobenius.DiagonalObject
import Canon.Lemmas.Links3.Frobenius.SplitFactor
import Canon.Published3.Frobenius.CobordismState

/-!
# Tests for the values of a two-dimensional field theory at cobordisms

* A connected cobordism has the value of its normal form: the multiplications of the ingoing
  circles, the handles, and the comultiplications of the outgoing circles. In particular the discs,
  the pairs of pants and the cylinder give the unit, the counit, the multiplication, the
  comultiplication and the identity.
* The value of a connected cobordism placed atop another one is the composite of the values.
* Values: for the functions on a finite set with weights `u i` the coefficients of the value at any
  cobordism, for labellings of the boundary circles by points. They are zero unless the labelling is
  constant on the components. A connected surface of genus `g` with `n` outgoing circles has the
  coefficient `u i ^ (1 - g - n)` if all its circles are labelled by `i`.
-/

namespace Published3.Frobenius.CobordismStateTests

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BarNatan BraidRep TensorProduct

open BarNatan.Smoothing (circles)

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The first part of the normal form of a connected cobordism with `l` ingoing circles. -/
def inPart (X : C) [MonObj X] : (l : ℕ) → (tensorPow X l ⟶ X)
  | 0 => η[X]
  | l + 1 => X ◁ inPart X l ≫ μ[X]

/-- The middle part of the normal form of a connected cobordism of genus `g`. -/
def handles (X : C) [FrobeniusObj X] : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | g + 1 => handles X g ≫ handle X

/-- The last part of the normal form of a connected cobordism with `m` outgoing circles. -/
def outPart (X : C) [ComonObj X] : (m : ℕ) → (X ⟶ tensorPow X m)
  | 0 => ε[X]
  | m + 1 => Δ[X] ≫ X ◁ outPart X m

/-- The comultiplication may be applied to either factor of its value. -/
theorem comul_comp_comul {X : C} [ComonObj X] {T : C} (f : X ⟶ T) :
    (Δ[X] ≫ X ◁ f) ≫ Δ[X] ▷ T ≫ (α_ X X T).hom = Δ[X] ≫ X ◁ (Δ[X] ≫ X ◁ f) := by
  rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right,
    MonoidalCategory.whiskerLeft_comp, ComonObj.comul_assoc_assoc]

/-- The state of genus `g` is the unit followed by `g` handles. -/
theorem unit_comp_handles (X : C) [FrobeniusObj X] : ∀ g : ℕ, η[X] ≫ handles X g = genusState X g
  | 0 => Category.comp_id _
  | g + 1 => by rw [handles, ← Category.assoc, unit_comp_handles X g, genusState]

/-- The handles commute with the multiplication. -/
theorem whiskerLeft_handles_comp_mul (X : C) [FrobeniusObj X] : ∀ g : ℕ,
    X ◁ handles X g ≫ μ[X] = μ[X] ≫ handles X g
  | 0 => by rw [handles, whiskerLeft_id, Category.id_comp, Category.comp_id]
  | g + 1 => by
    have h : X ◁ handle X ≫ μ[X] = μ[X] ≫ handle X := by
      rw [handle, ← Category.assoc μ[X], FrobeniusObj.mul_comul', MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    rw [handles, MonoidalCategory.whiskerLeft_comp, Category.assoc, h,
      reassoc_of% whiskerLeft_handles_comp_mul X g]

/-- Pairing the first of the factors that a comultiplication gives is a multiplication. -/
theorem comul_comp_pairing {X S T : C} [FrobeniusObj X] (f : S ⟶ X) (o : X ⟶ T) :
    X ◁ (f ≫ Δ[X] ≫ X ◁ o) ≫ (α_ X X T).inv ≫ (μ[X] ≫ ε[X]) ▷ T ≫ (λ_ T).hom =
      X ◁ f ≫ μ[X] ≫ o := by
  have h : X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X ≫ ε[X] ▷ X ≫ (λ_ X).hom = μ[X] := by
    rw [← reassoc_of% FrobeniusObj.mul_comul' X, ComonObj.counit_comul_assoc, Iso.inv_hom_id,
      Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, reassoc_of% h]

/-- The handles commute. -/
theorem handle_comp_handles (X : C) [FrobeniusObj X] : ∀ g : ℕ,
    handle X ≫ handles X g = handles X (g + 1)
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | g + 1 => by
    rw [handles, ← Category.assoc, handle_comp_handles X g]
    rfl

/-- The numbers of handles add up. -/
theorem handles_comp_handles (X : C) [FrobeniusObj X] (g : ℕ) : ∀ h : ℕ,
    handles X g ≫ handles X h = handles X (g + h)
  | 0 => Category.comp_id _
  | h + 1 => by
    rw [handles, ← Category.assoc, handles_comp_handles X g h]
    rfl

/-- Comultiplications followed by as many multiplications are handles. -/
theorem outPart_comp_inPart (X : C) [FrobeniusObj X] : ∀ m : ℕ,
    outPart X (m + 1) ≫ inPart X (m + 1) = handles X m
  | 0 => by
    change (Δ[X] ≫ X ◁ ε[X]) ≫ X ◁ η[X] ≫ μ[X] = 𝟙 X
    rw [ComonObj.comul_counit, MonObj.mul_one, Iso.inv_hom_id]
  | m + 1 => by
    have h : (Δ[X] ≫ X ◁ outPart X (m + 1)) ≫ X ◁ inPart X (m + 1) ≫ μ[X] =
        Δ[X] ≫ μ[X] ≫ handles X m := by
      rw [Category.assoc, ← whiskerLeft_comp_assoc, outPart_comp_inPart X m,
        whiskerLeft_handles_comp_mul]
    exact h.trans ((Category.assoc _ _ _).symm.trans (handle_comp_handles X m))

variable [SymmetricCategory C] (A : CommFrob.Obj C)

/-- The normal form of a connected surface all of whose boundary circles are outgoing. -/
theorem outgoingState_of_connected : ∀ {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))),
    (∀ i j, S.rel.r (circle i) (circle j)) → S.closed = 0 →
      outgoingState A (m + 1) S = genusState A.X (S.genus (circle 0)) ≫ outPart A.X (m + 1)
  | 0, S, _, hc => by
    have h : outgoingState A 0 (dropFirst S) = 𝟙 (𝟙_ C) := by
      let := endUnitCommMonoid (C := C)
      change Multiset.prod (M := End (𝟙_ C)) (S.closed.map _) = 𝟙 (𝟙_ C)
      rw [hc]
      rfl
    rw [outgoingState_succ_of_forall A S fun j => j.elim0, h]
    change (λ_ (𝟙_ C)).inv ≫ (_ ⊗ₘ 𝟙 (𝟙_ C)) = _ ≫ Δ[A.X] ≫ A.X ◁ ε[A.X]
    rw [tensorHom_id, unitors_inv_equal, ← rightUnitor_inv_naturality, ComonObj.comul_counit]
  | m + 1, S, hS, hc => by
    have hg : S.genus (circle 1) = S.genus (circle 0) := S.genus_congr _ _ (hS 1 0)
    rw [outgoingState_succ A S (hS 0 (0 : Fin (m + 1)).succ),
      outgoingState_of_connected (dropFirst S) (fun i j => hS i.succ j.succ) hc, Category.assoc,
      ← hg]
    exact congrArg _ (comul_comp_comul (outPart A.X m))

/-- **The normal form**: a connected cobordism of genus `g` with boundary has as its value the
multiplications of its ingoing circles, followed by `g` handles and by the comultiplications of its
outgoing circles. -/
theorem cobordismState_of_connected : ∀ {l m : ℕ} (S : Cobordism (circles l) (circles m))
    (x : Port (circles l) (circles m)), (∀ y z, S.rel.r y z) → S.closed = 0 →
      cobordismState A l m S = inPart A.X l ≫ handles A.X (S.genus x) ≫ outPart A.X m
  | 0, 0, _, x, _, _ => x.elim (fun i => i.elim0) fun i => i.elim Fin.elim0 Fin.elim0
  | 0, m + 1, S, x, hS, hc => by
    refine (outgoingState_of_connected A S (fun _ _ => hS _ _) hc).trans ?_
    rw [S.genus_congr _ _ (hS (circle 0) x), ← unit_comp_handles, Category.assoc]
    rfl
  | l + 1, m, S, x, hS, hc => by
    rw [cobordismState, cobordismState_of_connected (turnFirst S) (circle 0) (fun _ _ => hS _ _) hc,
      ← Category.assoc (inPart _ _)]
    refine (comul_comp_pairing _ _).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% whiskerLeft_handles_comp_mul,
      show (turnFirst S).genus (circle 0) = S.genus x from S.genus_congr _ _ (hS _ _)]
    exact (Category.assoc _ _ _).symm

/-- The disc with an outgoing boundary circle is the unit. -/
theorem cobordismState_unit :
    cobordismState A 0 1 (Cobordism.elementary 1 0) = η[A.X] ≫ (ρ_ A.X).inv := by
  rw [cobordismState_of_connected A _ (circle 0) (fun _ _ => trivial) rfl]
  exact congrArg _ ((Category.id_comp _).trans (ComonObj.comul_counit A.X))

/-- The disc with an ingoing boundary circle is the counit. -/
theorem cobordismState_counit :
    cobordismState A 1 0 (Cobordism.elementary 0 1) = (ρ_ A.X).hom ≫ ε[A.X] := by
  rw [cobordismState_of_connected A _ (ingoingCircle 0) (fun _ _ => trivial) rfl]
  exact congrArg₂ (· ≫ ·) (MonObj.mul_one A.X) (Category.id_comp _)

/-- The pair of pants with two ingoing boundary circles is the multiplication. -/
theorem cobordismState_mul : cobordismState A 2 1 (Cobordism.elementary 1 2) =
    A.X ◁ (ρ_ A.X).hom ≫ μ[A.X] ≫ (ρ_ A.X).inv := by
  rw [cobordismState_of_connected A _ (circle 0) (fun _ _ => trivial) rfl]
  exact (congrArg₂ (fun f g => (A.X ◁ f ≫ μ[A.X]) ≫ g) (MonObj.mul_one A.X)
    ((Category.id_comp _).trans (ComonObj.comul_counit A.X))).trans (Category.assoc _ _ _)

/-- The pair of pants with two outgoing boundary circles is the comultiplication. -/
theorem cobordismState_comul : cobordismState A 1 2 (Cobordism.elementary 2 1) =
    (ρ_ A.X).hom ≫ Δ[A.X] ≫ A.X ◁ (ρ_ A.X).inv := by
  rw [cobordismState_of_connected A _ (circle 0) (fun _ _ => trivial) rfl]
  exact (congrArg₂ (fun f g => f ≫ 𝟙 A.X ≫ Δ[A.X] ≫ A.X ◁ g) (MonObj.mul_one A.X)
    (ComonObj.comul_counit A.X)).trans (congrArg _ (Category.id_comp _))

/-- The cylinder is the identity. -/
theorem cobordismState_id : cobordismState A 1 1 (Cobordism.id (circles 1)) = 𝟙 _ := by
  rw [cobordismState_of_connected A _ (circle 0) (by decide) rfl]
  exact (congrArg₂ (· ≫ ·) (MonObj.mul_one A.X)
    ((Category.id_comp _).trans (ComonObj.comul_counit A.X))).trans (Iso.hom_inv_id _)

/-- **Sewing**: the value of a connected cobordism placed atop another one is the composite of the
values. -/
theorem cobordismState_comp (l m n g h : ℕ) (x : Port (circles l) (circles n)) :
    cobordismState A l n ((Cobordism.connected (circles l) (circles (m + 1)) g).comp
        (Cobordism.connected (circles (m + 1)) (circles n) h)) =
      cobordismState A l (m + 1) (Cobordism.connected _ _ g) ≫
        cobordismState A (m + 1) n (Cobordism.connected _ _ h) := by
  have hw : (Cobordism.connected (circles l) (circles (m + 1)) g).totalWeight +
      (Cobordism.connected (circles (m + 1)) (circles n) h).totalWeight =
        partWeight (circles l) (circles n) (g + h + m) Finset.univ := by
    rw [Khovanov.weight_connected_circles g (circle 0),
      Khovanov.weight_connected_circles h (ingoingCircle 0), partWeight_univ_circles,
      Khovanov.card_circles, Khovanov.card_circles, Khovanov.card_circles]
    push_cast
    ring
  rw [Cobordism.comp_eq_connected _ _ (Cobordism.glue_connected_right _ h fun _ =>
      ⟨Sum.inr (0 : Fin (m + 1)), trivial⟩) rfl rfl x (g + h + m) hw,
    cobordismState_of_connected A _ x (fun _ _ => trivial) rfl,
    cobordismState_of_connected A _ (circle 0) (fun _ _ => trivial) rfl,
    cobordismState_of_connected A _ (ingoingCircle 0) (fun _ _ => trivial) rfl]
  change _ ≫ handles A.X (g + h + m) ≫ _ = (_ ≫ handles A.X g ≫ _) ≫ _ ≫ handles A.X h ≫ _
  rw [Category.assoc, Category.assoc, reassoc_of% outPart_comp_inPart A.X m,
    reassoc_of% handles_comp_handles A.X m h, reassoc_of% handles_comp_handles A.X g (m + h),
    Nat.add_comm m h, Nat.add_assoc]

end Category

section Values

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [CommRing k] (u : ι → kˣ)

/-- The coefficients after the split of a factor: the new factor has the label of the split one. -/
theorem coeff_splitFactor : ∀ {m : ℕ} (j : Fin m) (ℓ : Fin (m + 1) → ι),
    diagonalCoeff u (m + 1) ℓ ∘ₗ (splitFactor (diagonalObj u).X m j).hom =
      (if ℓ 0 = ℓ j.succ then (((u (ℓ 0))⁻¹ : kˣ) : k) else 0) • diagonalCoeff u m (Fin.tail ℓ)
  | m + 1, j, ℓ => by
    induction j using Fin.cases with
    | zero => exact diagonalCoeff_comul u m ℓ
    | succ i =>
      refine TensorProduct.ext' fun (x : ι → k)
        (y : (tensorPow (diagonalObj u).X m : ModuleCat k)) => ?_
      have h : diagonalCoeff u (m + 2) ℓ ∘ₗ
          (braidFirst (diagonalObj u).X (tensorPow (diagonalObj u).X m)).hom.hom ∘ₗ
            TensorProduct.mk k (ι → k)
              ((ι → k) ⊗[k] (tensorPow (diagonalObj u).X m : ModuleCat k)) x =
          x (ℓ 1) • diagonalCoeff u (m + 1) (Fin.cons (ℓ 0) (Fin.tail (Fin.tail ℓ))) :=
        TensorProduct.ext' fun a b => mul_left_comm _ _ _
      refine (LinearMap.congr_fun h ((splitFactor (diagonalObj u).X m i).hom y)).trans ?_
      exact (congrArg (x (ℓ 1) * ·) (LinearMap.congr_fun
        (coeff_splitFactor i (Fin.cons (ℓ 0) (Fin.tail (Fin.tail ℓ)))) y)).trans
          (mul_left_comm _ _ _)

/-- The product of the values of the closed components. -/
theorem closed_prod (s : Multiset ℕ) :
    letI := endUnitCommMonoid (C := ModuleCat k)
    (Multiset.prod (M := End (𝟙_ (ModuleCat k)))
      (s.map fun g => genusState (diagonalObj u).X g ≫ ε[(diagonalObj u).X])).hom (1 : k) =
      (s.map fun g => ∑ i, (u i : k) * (((u i)⁻¹ : kˣ) : k) ^ g).prod := by
  let := endUnitCommMonoid (C := ModuleCat k)
  induction s using Multiset.induction with
  | empty => rfl
  | cons g s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← ih,
      ← closed_diagonalObj]
    have h (f : k →ₗ[k] k) (c : k) : f c = f 1 * c := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, _root_.mul_one]
    exact h (genusState (diagonalObj u).X g ≫ ε[(diagonalObj u).X]).hom _

omit [Fintype ι] [DecidableEq ι] in
/-- The factor of a later circle is its factor in the surface without the first circle. -/
theorem factor_succ {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))) (ℓ : Fin (m + 1) → ι)
    (i : Fin m) :
    (if ∃ j > i.succ, S.rel.r (circle i.succ) (circle j) then (((u (ℓ i.succ))⁻¹ : kˣ) : k)
      else (((u (ℓ i.succ))⁻¹ : kˣ) : k) ^ S.genus (circle i.succ)) =
    if ∃ j > i, (dropFirst S).rel.r (circle i) (circle j) then (((u (Fin.tail ℓ i))⁻¹ : kˣ) : k)
      else (((u (Fin.tail ℓ i))⁻¹ : kˣ) : k) ^ (dropFirst S).genus (circle i) := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨j, hj, h⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
    exact ⟨j, Fin.succ_lt_succ_iff.1 hj, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hj, h⟩

/-- The coefficients of the state of a surface for the functions on a finite set: the one at a
labelling `ℓ` of the boundary circles is zero unless `ℓ` is constant on the components. If it is,
every circle labelled by `i` gives the factor `(u i)⁻¹`, except for the last one of its component,
which gives the factor `(u i)⁻¹ ^ g` for the genus `g` of the component. -/
theorem coeff_outgoingState : ∀ {m : ℕ} (S : Cobordism (circles 0) (circles m)) (ℓ : Fin m → ι),
    diagonalCoeff u m ℓ ((outgoingState (diagonalObj u) m S).hom (1 : k)) =
      (S.closed.map fun g => ∑ i, (u i : k) * (((u i)⁻¹ : kˣ) : k) ^ g).prod *
        if ∀ i j, S.rel.r (circle i) (circle j) → ℓ i = ℓ j then
          ∏ i, if ∃ j > i, S.rel.r (circle i) (circle j) then (((u (ℓ i))⁻¹ : kˣ) : k)
            else (((u (ℓ i))⁻¹ : kˣ) : k) ^ S.genus (circle i)
        else 0
  | 0, S, ℓ => by
    rw [if_pos fun i => i.elim0, Fin.prod_univ_zero, _root_.mul_one]
    exact closed_prod u S.closed
  | m + 1, S, ℓ => by
    have ih := coeff_outgoingState (dropFirst S) (Fin.tail ℓ)
    have hc : (dropFirst S).closed = S.closed := rfl
    rw [Fin.prod_univ_succ]
    simp only [factor_succ]
    by_cases h : ∃ j : Fin m, S.rel.r (circle 0) (circle j.succ)
    · obtain ⟨f, hf⟩ := h
      rw [outgoingState_succ _ S hf]
      refine (LinearMap.congr_fun (coeff_splitFactor u f ℓ) _).trans ?_
      refine (congrArg (_ * ·) ih).trans ?_
      have h1 : (∀ i j, S.rel.r (circle i) (circle j) → ℓ i = ℓ j) ↔ ℓ 0 = ℓ f.succ ∧
          ∀ i j, (dropFirst S).rel.r (circle i) (circle j) → Fin.tail ℓ i = Fin.tail ℓ j := by
        refine ⟨fun H => ⟨H _ _ hf, fun i j hij => H _ _ hij⟩, fun ⟨H0, H⟩ i j hij => ?_⟩
        have H' : ∀ j, S.rel.r (circle 0) (circle j) → ℓ 0 = ℓ j := fun j hj => by
          induction j using Fin.cases with
          | zero => rfl
          | succ j => exact H0.trans (H f j (S.rel.trans (S.rel.symm hf) hj))
        induction i using Fin.cases with
        | zero => exact H' j hij
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (H' _ (S.rel.symm hij)).symm
          | succ j => exact H i j hij
      have h0 : ∃ j > 0, S.rel.r (circle 0) (circle j) := ⟨f.succ, Fin.succ_pos f, hf⟩
      rw [if_pos h0, if_congr h1 rfl rfl, ite_and, hc]
      split_ifs <;> ring
    · rw [outgoingState_succ_of_forall _ S (not_exists.1 h)]
      refine (congrArg₂ (· * ·)
        (congrFun (genusState_diagonalObj u (S.genus (circle 0))) (ℓ 0)) ih).trans ?_
      have h0 : ¬∃ j > 0, S.rel.r (circle 0) (circle j) := fun ⟨j, hj, e⟩ => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
        exact h ⟨j, e⟩
      have h1 : (∀ i j, S.rel.r (circle i) (circle j) → ℓ i = ℓ j) ↔
          ∀ i j, (dropFirst S).rel.r (circle i) (circle j) → Fin.tail ℓ i = Fin.tail ℓ j := by
        refine ⟨fun H i j hij => H _ _ hij, fun H i j hij => ?_⟩
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j => exact absurd ⟨j, hij⟩ h
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd ⟨i, S.rel.symm hij⟩ h
          | succ j => exact H i j hij
      rw [if_neg h0, if_congr h1 rfl rfl, hc]
      split_ifs <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- The labelling of the boundary circles after the ingoing circle `0` is taken as outgoing. -/
theorem labelling_turnedPort {l m : ℕ} (a : Fin (l + 1) → ι) (ℓ : Fin m → ι) :
    ∀ x, labelling (Fin.tail a) (Fin.cons (a 0) ℓ) x = labelling a ℓ (turnedPort x)
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl _) => rfl
  | Sum.inr (Sum.inr i) => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- Every boundary circle is a boundary circle after the ingoing circle `0` is taken as outgoing. -/
theorem turnedPort_surjective (l m : ℕ) : Function.Surjective (turnedPort (l := l) (m := m))
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl i) => by
    induction i using Fin.cases with
    | zero => exact ⟨circle 0, rfl⟩
    | succ i => exact ⟨ingoingCircle i, rfl⟩
  | Sum.inr (Sum.inr i) => ⟨circle (Fin.succ i), rfl⟩

/-- **The coefficients of the value at a cobordism** for the functions on a finite set. The one at
the labels `a` of the ingoing circles and the labels `ℓ` of the outgoing circles is zero unless the
labelling is constant on the components. If it is, a component of genus `g` with the label `i` gives
the factor `(u i)⁻¹ ^ g` and a factor `(u i)⁻¹` for every outgoing circle but one; if it has no
outgoing circle, it gives `u i * (u i)⁻¹ ^ g`. -/
theorem coeff_cobordismState : ∀ {l m : ℕ} (S : Cobordism (circles l) (circles m)) (a : Fin l → ι)
    (ℓ : Fin m → ι),
    diagonalCoeff u m ℓ ((cobordismState (diagonalObj u) l m S).hom (diagonalBasis u l a)) =
      (S.closed.map fun g => ∑ i, (u i : k) * (((u i)⁻¹ : kˣ) : k) ^ g).prod *
        if ∀ x y, S.rel.r x y → labelling a ℓ x = labelling a ℓ y then
          (∏ i, if (∃ j < i, S.rel.r (ingoingCircle i) (ingoingCircle j)) ∨
              ∃ j, S.rel.r (ingoingCircle i) (circle j) then 1
            else (u (a i) : k) * (((u (a i))⁻¹ : kˣ) : k) ^ S.genus (ingoingCircle i)) *
          ∏ i, if ∃ j > i, S.rel.r (circle i) (circle j) then (((u (ℓ i))⁻¹ : kˣ) : k)
            else (((u (ℓ i))⁻¹ : kˣ) : k) ^ S.genus (circle i)
        else 0
  | 0, m, S, a, ℓ => by
    refine (coeff_outgoingState u S ℓ).trans ?_
    rw [Fin.prod_univ_zero, _root_.one_mul]
    refine congrArg _ (if_congr ⟨fun h x y e => ?_, fun h i j e => h _ _ e⟩ rfl rfl)
    obtain i | i | i := x
    · exact i.elim0
    · exact Fin.elim0 i
    obtain j | j | j := y
    · exact j.elim0
    · exact Fin.elim0 j
    exact h i j e
  | l + 1, m, S, a, ℓ => by
    have ih := coeff_cobordismState (turnFirst S) (Fin.tail a) (Fin.cons (a 0) ℓ)
    refine (LinearMap.congr_fun (diagonalCoeff_pairing u m ℓ (a 0)) _).trans ?_
    refine (congrArg ((u (a 0) : k) * ·) ih).trans ?_
    have h1 : (∀ x y, (turnFirst S).rel.r x y → labelling (Fin.tail a) (Fin.cons (a 0) ℓ) x =
        labelling (Fin.tail a) (Fin.cons (a 0) ℓ) y) ↔
          ∀ x y, S.rel.r x y → labelling a ℓ x = labelling a ℓ y := by
      simp only [labelling_turnedPort]
      exact ((turnedPort_surjective l m).forall₂ (p := fun x y =>
        S.rel.r x y → labelling a ℓ x = labelling a ℓ y)).symm
    have h2 (i : Fin l) : ((∃ j < i, (turnFirst S).rel.r (ingoingCircle i) (ingoingCircle j)) ∨
        ∃ j, (turnFirst S).rel.r (ingoingCircle i) (circle j)) ↔
          (∃ j < i.succ, S.rel.r (ingoingCircle i.succ) (ingoingCircle j)) ∨
            ∃ j, S.rel.r (ingoingCircle i.succ) (circle j) := by
      simp only [Fin.exists_fin_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, true_and, or_assoc]
      exact or_left_comm
    have h3 (i : Fin m) : (∃ j > i.succ, (turnFirst S).rel.r (circle i.succ) (circle j)) ↔
        ∃ j > i, S.rel.r (circle i) (circle j) := by
      simp only [Fin.exists_fin_succ, gt_iff_lt, Fin.succ_lt_succ_iff, Fin.not_lt_zero, false_and,
        false_or]
      rfl
    have h4 : (∃ j > 0, (turnFirst S).rel.r (circle 0) (circle j)) ↔
        (∃ j < 0, S.rel.r (ingoingCircle 0) (ingoingCircle j)) ∨
          ∃ j, S.rel.r (ingoingCircle 0) (circle j) := by
      simp only [Fin.exists_fin_succ (n := m), gt_iff_lt, lt_self_iff_false, Fin.not_lt_zero,
        Fin.succ_pos, false_and, true_and, false_or, exists_false]
      rfl
    rw [if_congr h1 rfl rfl, Fin.prod_univ_succ (n := m), Fin.prod_univ_succ (n := l)]
    simp only [h2, h3, h4]
    have hu (c p q : k) : (u (a 0) : k) * (c * (p * ((((u (a 0))⁻¹ : kˣ) : k) * q))) =
        c * (1 * p * q) := by
      linear_combination c * p * q * Units.mul_inv (u (a 0))
    have hc : (turnFirst S).closed = S.closed := rfl
    have hg1 (i : Fin l) : (turnFirst S).genus (ingoingCircle i) =
      S.genus (ingoingCircle i.succ) := rfl
    have hg2 (i : Fin m) : (turnFirst S).genus (circle i.succ) = S.genus (circle i) := rfl
    have hg3 : (turnFirst S).genus (circle 0) = S.genus (ingoingCircle 0) := rfl
    simp only [hc, hg1, hg2, hg3, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    split_ifs
    · exact hu _ _ _
    · ring
    · ring

/-- Cylinders over any number of circles have the value of the identity. -/
theorem coeff_cobordismState_id (m : ℕ) (a ℓ : Fin m → ι) :
    diagonalCoeff u m ℓ ((cobordismState (diagonalObj u) m m (Cobordism.id (circles m))).hom
      (diagonalBasis u m a)) = if a = ℓ then 1 else 0 := by
  have h0 (i : Fin m) : (∃ j < i, (Cobordism.id (circles m)).rel.r (ingoingCircle i)
      (ingoingCircle j)) ∨ ∃ j, (Cobordism.id (circles m)).rel.r (ingoingCircle i) (circle j) :=
    Or.inr ⟨i, rfl⟩
  have h1 (i : Fin m) : ¬∃ j > i, (Cobordism.id (circles m)).rel.r (circle i) (circle j) :=
    fun ⟨_, hj, e⟩ => hj.ne (Sum.inl_injective (Sum.inr_injective e))
  have h2 : (∀ x y, (Cobordism.id (circles m)).rel.r x y → labelling a ℓ x = labelling a ℓ y) ↔
      a = ℓ := by
    refine ⟨fun h => funext fun i => h (ingoingCircle i) (circle i) rfl, ?_⟩
    rintro rfl x y e
    have hl : ∀ x : Port (circles m) (circles m),
        labelling a a (Cobordism.idLabel _ x) = labelling a a x
      | Sum.inl i => i.elim0
      | Sum.inr (Sum.inl _) => rfl
      | Sum.inr (Sum.inr _) => rfl
    exact (hl x).symm.trans ((congrArg _ e).trans (hl y))
  rw [coeff_cobordismState, if_congr h2 rfl rfl, Finset.prod_congr rfl fun i _ => if_pos (h0 i),
    Finset.prod_congr rfl fun i _ => if_neg (h1 i)]
  simp [Cobordism.id]

/-- A connected surface of genus `g` with `n = m + 1` outgoing circles has the coefficient
`u i ^ (1 - g - n)` if all its boundary circles are labelled by `i`. -/
theorem coeff_cobordismState_of_connected {l m : ℕ} (S : Cobordism (circles l) (circles (m + 1)))
    (hS : ∀ x y, S.rel.r x y) (hc : S.closed = 0) (i : ι) :
    diagonalCoeff u (m + 1) (fun _ => i) ((cobordismState (diagonalObj u) l (m + 1) S).hom
        (diagonalBasis u l fun _ => i)) =
      (((u i)⁻¹ : kˣ) : k) ^ (S.genus (circle 0) + m) := by
  have h0 (j : Fin l) : (∃ j' < j, S.rel.r (ingoingCircle j) (ingoingCircle j')) ∨
      ∃ j', S.rel.r (ingoingCircle j) (circle j') := Or.inr ⟨0, hS _ _⟩
  have h1 (j : Fin m) : ∃ j' > j.castSucc, S.rel.r (circle j.castSucc) (circle j') :=
    ⟨Fin.last m, Fin.castSucc_lt_last j, hS _ _⟩
  have h2 : ¬∃ j > Fin.last m, S.rel.r (circle (Fin.last m)) (circle j) := fun ⟨j, hj, _⟩ =>
    absurd hj (Fin.le_last j).not_gt
  have h3 : ∀ x : Port (circles l) (circles (m + 1)),
      labelling (fun _ => i) (fun _ => i) x = i
    | Sum.inl j => j.elim0
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl
  rw [coeff_cobordismState, hc, if_pos fun x y _ => (h3 x).trans (h3 y).symm,
    Fin.prod_univ_castSucc, if_neg h2, Finset.prod_congr rfl fun j _ => if_pos (h0 j),
    Finset.prod_congr rfl fun j _ => if_pos (h1 j), Finset.prod_const_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, S.genus_congr _ _ (hS (circle (Fin.last m)) (circle 0)),
    Multiset.map_zero, Multiset.prod_zero, _root_.one_mul, _root_.one_mul, ← pow_add, add_comm]

end Values

end Published3.Frobenius.CobordismStateTests
