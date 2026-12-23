/-
Ends maps of homotopy pullbacks.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful

/-!
# Ends maps of homotopy pullbacks

A map cartesian over the pairs of ends is a weak equivalence on the fibres over a pair of ends,
and the maps to the ends are cartesian for maps of homotopy pullbacks.

## Main results

* `BraidedDualizability.FramedPart.isWeakEquivalence_fibre_of_isHomotopyPullback`
* `BraidedDualizability.FramedPart.isHomotopyPullback_endsMap_hoPullbackFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

namespace BraidedDualizability.FramedPart

/-- The two ends of the arrows of a simplicial space. -/
noncomputable abbrev endsMap (Z : SimplicialObject SSet.{u}) : Z _⦋1⦌ ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ :=
  lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

theorem endsMap_naturality {Z Z' : SimplicialObject SSet.{u}} (φ : Z' ⟶ Z) :
    endsMap Z' ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) = φ.app (op ⦋1⦌) ≫ endsMap Z := by
  ext : 1 <;> simp

/-- A homotopy pullback square of Kan complexes has equivalent homotopy fibres. -/
theorem isWeakEquivalence_fibre_of_isHomotopyPullback {A B W P : SSet.{u}} {D : W ⟶ P}
    {a : W ⟶ A} {ψ : P ⟶ B} {d : A ⟶ B} [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex W] [SSet.KanComplex P] (sq : IsHomotopyPullback a D d ψ) (y : Δ[0] ⟶ P)
    (z : Δ[0] ⟶ B) (hf : D ≫ ψ = a ≫ d) (hg : y ≫ ψ = 𝟙 _ ≫ z) :
    IsWeakEquivalence
      (hoPullback.map (f := D) (g := y) (f' := d) (g' := z) a (𝟙 _) ψ hf hg) := by
  rw [Category.id_comp] at hg
  subst hg
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let χ := hoPullback.map (f := D) (g := 𝟙 P) (f' := d) (g' := ψ) a (𝟙 _) ψ hf (by simp)
  have hχ : IsWeakEquivalence χ := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id _) ?_
    rw [hoPullback.lift_map]
    convert sq.isWeakEquivalence_lift using 1
    exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)
  have := kanComplex_hoPullback D (𝟙 P)
  have := kanComplex_hoPullback d ψ
  have h₁ := isHomotopyPullback_hoPullback_map_snd D (𝟙 P) y
  have h₂ := isHomotopyPullback_hoPullback_map_snd d ψ y
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hχ
    (isWeakEquivalence_id (Δ[0] : SSet.{u})) (isWeakEquivalence_id P)
    (f := hoPullback.snd D (𝟙 P)) (g := y) (f' := hoPullback.snd d ψ) (g' := y)
    (by simp [χ]) (by simp)
  have hu : IsWeakEquivalence (hoPullback.map (f := D) (g := y ≫ 𝟙 P) (f' := D) (g' := y)
      (𝟙 W) (𝟙 _) (𝟙 P) (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  refine IsWeakEquivalence.of_comp_left hu (IsWeakEquivalence.of_comp_right
    h₂.isWeakEquivalence_lift ?_)
  refine (congrArg IsWeakEquivalence ?_).mp (h₁.isWeakEquivalence_lift.comp hM)
  rw [hoPullback.map_comp, hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  · simp

/-- Equivalences in the levels `0` and `1` make the square of the ends homotopy cartesian. -/
theorem isHomotopyPullback_endsMap_of_isWeakEquivalence {Z Z' : SimplicialObject SSet.{u}}
    (φ : Z' ⟶ Z) [SSet.KanComplex (Z' _⦋0⦌)] [SSet.KanComplex (Z' _⦋1⦌)]
    [SSet.KanComplex (Z _⦋0⦌)] [SSet.KanComplex (Z _⦋1⦌)]
    (h0 : IsWeakEquivalence (φ.app (op ⦋0⦌))) (h1 : IsWeakEquivalence (φ.app (op ⦋1⦌))) :
    IsHomotopyPullback (φ.app (op ⦋1⦌)) (endsMap Z') (endsMap Z)
      (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
  have := kanComplex_tensor (Z' _⦋0⦌) (Z' _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  refine .of_isWeakEquivalence_lift (endsMap_naturality φ).symm ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      (isWeakEquivalence_tensorHom_of_kanComplex h0 h0)) ?_
  rwa [hoPullback.lift_fst]

variable {A B C A' B' C' : SimplicialObject SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'}
  {g' : B' ⟶ C'} {α : A' ⟶ A} {β : B' ⟶ B} {γ : C' ⟶ C}

/-- Levelwise homotopy fibre products of maps full and faithful on arrows are full and faithful
on arrows. -/
theorem isHomotopyPullback_endsMap_hoPullbackFunctor (h₁ : f' ≫ γ = α ≫ f) (h₂ : g' ≫ γ = β ≫ g)
    (kA : ∀ b, SSet.KanComplex (A.obj b)) (kB : ∀ b, SSet.KanComplex (B.obj b))
    (kC : ∀ b, SSet.KanComplex (C.obj b)) (kA' : ∀ b, SSet.KanComplex (A'.obj b))
    (kB' : ∀ b, SSet.KanComplex (B'.obj b)) (kC' : ∀ b, SSet.KanComplex (C'.obj b))
    (hα : IsHomotopyPullback (α.app (op ⦋1⦌)) (endsMap A') (endsMap A)
      (α.app (op ⦋0⦌) ⊗ₘ α.app (op ⦋0⦌)))
    (hβ : IsHomotopyPullback (β.app (op ⦋1⦌)) (endsMap B') (endsMap B)
      (β.app (op ⦋0⦌) ⊗ₘ β.app (op ⦋0⦌)))
    (hγ : IsHomotopyPullback (γ.app (op ⦋1⦌)) (endsMap C') (endsMap C)
      (γ.app (op ⦋0⦌) ⊗ₘ γ.app (op ⦋0⦌))) :
    IsHomotopyPullback ((hoPullbackFunctor.map α β γ h₁ h₂).app (op ⦋1⦌))
      (endsMap (hoPullbackFunctor f' g')) (endsMap (hoPullbackFunctor f g))
      ((hoPullbackFunctor.map α β γ h₁ h₂).app (op ⦋0⦌) ⊗ₘ
        (hoPullbackFunctor.map α β γ h₁ h₂).app (op ⦋0⦌)) := by
  have := kA (op ⦋0⦌); have := kA (op ⦋1⦌); have := kB (op ⦋0⦌); have := kB (op ⦋1⦌)
  have := kC (op ⦋0⦌); have := kC (op ⦋1⦌); have := kA' (op ⦋0⦌); have := kA' (op ⦋1⦌)
  have := kB' (op ⦋0⦌); have := kB' (op ⦋1⦌); have := kC' (op ⦋0⦌); have := kC' (op ⦋1⦌)
  have := kanComplex_tensor (A _⦋0⦌) (A _⦋0⦌)
  have := kanComplex_tensor (B _⦋0⦌) (B _⦋0⦌)
  have := kanComplex_tensor (C _⦋0⦌) (C _⦋0⦌)
  have := kanComplex_tensor (A' _⦋0⦌) (A' _⦋0⦌)
  have := kanComplex_tensor (B' _⦋0⦌) (B' _⦋0⦌)
  have := kanComplex_tensor (C' _⦋0⦌) (C' _⦋0⦌)
  have a₁ : f'.app (op ⦋1⦌) ≫ γ.app (op ⦋1⦌) = α.app (op ⦋1⦌) ≫ f.app (op ⦋1⦌) :=
    congrArg (fun t => t.app (op ⦋1⦌)) h₁
  have a₂ : g'.app (op ⦋1⦌) ≫ γ.app (op ⦋1⦌) = β.app (op ⦋1⦌) ≫ g.app (op ⦋1⦌) :=
    congrArg (fun t => t.app (op ⦋1⦌)) h₂
  have a₁' : f'.app (op ⦋0⦌) ≫ γ.app (op ⦋0⦌) = α.app (op ⦋0⦌) ≫ f.app (op ⦋0⦌) :=
    congrArg (fun t => t.app (op ⦋0⦌)) h₁
  have a₂' : g'.app (op ⦋0⦌) ≫ γ.app (op ⦋0⦌) = β.app (op ⦋0⦌) ≫ g.app (op ⦋0⦌) :=
    congrArg (fun t => t.app (op ⦋0⦌)) h₂
  let f₂ := f.app (op ⦋0⦌) ⊗ₘ f.app (op ⦋0⦌)
  let g₂ := g.app (op ⦋0⦌) ⊗ₘ g.app (op ⦋0⦌)
  let f₂' := f'.app (op ⦋0⦌) ⊗ₘ f'.app (op ⦋0⦌)
  let g₂' := g'.app (op ⦋0⦌) ⊗ₘ g'.app (op ⦋0⦌)
  have d₁ : f₂' ≫ (γ.app (op ⦋0⦌) ⊗ₘ γ.app (op ⦋0⦌)) =
      (α.app (op ⦋0⦌) ⊗ₘ α.app (op ⦋0⦌)) ≫ f₂ := by
    simp only [f₂, f₂', tensorHom_comp_tensorHom]
    exact congrArg (fun t => t ⊗ₘ t) a₁'
  have d₂ : g₂' ≫ (γ.app (op ⦋0⦌) ⊗ₘ γ.app (op ⦋0⦌)) =
      (β.app (op ⦋0⦌) ⊗ₘ β.app (op ⦋0⦌)) ≫ g₂ := by
    simp only [g₂, g₂', tensorHom_comp_tensorHom]
    exact congrArg (fun t => t ⊗ₘ t) a₂'
  have w : hoPullback.map (α.app (op ⦋1⦌)) (β.app (op ⦋1⦌)) (γ.app (op ⦋1⦌)) a₁ a₂ ≫
      hoPullback.map (f' := f₂) (g' := g₂) (endsMap A) (endsMap B) (endsMap C)
        (endsMap_naturality f).symm (endsMap_naturality g).symm =
      hoPullback.map (f' := f₂') (g' := g₂') (endsMap A') (endsMap B') (endsMap C')
        (endsMap_naturality f').symm (endsMap_naturality g').symm ≫
      hoPullback.map (α.app (op ⦋0⦌) ⊗ₘ α.app (op ⦋0⦌)) (β.app (op ⦋0⦌) ⊗ₘ β.app (op ⦋0⦌))
        (γ.app (op ⦋0⦌) ⊗ₘ γ.app (op ⦋0⦌)) d₁ d₂ := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ hα.w hβ.w hγ.w
  have := kanComplex_hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌))
  have := kanComplex_hoPullback (f'.app (op ⦋0⦌)) (g'.app (op ⦋0⦌))
  have := kanComplex_hoPullback f₂ g₂
  have := kanComplex_hoPullback f₂' g₂'
  have := kanComplex_hoPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))
  have := kanComplex_hoPullback (f'.app (op ⦋1⦌)) (g'.app (op ⦋1⦌))
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift w
    (isWeakEquivalence_lift_hoPullback_map (hp₁ := a₁) (hq₁ := a₂)
      (hp₂ := (endsMap_naturality f').symm) (hq₂ := (endsMap_naturality g').symm)
      (hf₁ := (endsMap_naturality f).symm) (hg₁ := (endsMap_naturality g).symm)
      (hf₂ := d₁) (hg₂ := d₂) (wX := hα.w) (wY := hβ.w) (wZ := hγ.w)
      hα.isWeakEquivalence_lift hβ.isWeakEquivalence_lift hγ.isWeakEquivalence_lift w)
  have tf : ∀ {X Y : SSet.{u}} (t : X ⟶ Y), (t ⊗ₘ t) ≫ fst Y Y = fst X X ≫ t :=
    fun t => tensorHom_fst t t
  have ts : ∀ {X Y : SSet.{u}} (t : X ⟶ Y), (t ⊗ₘ t) ≫ snd Y Y = snd X X ≫ t :=
    fun t => tensorHom_snd t t
  let e : hoPullback f₂ g₂ ⟶ hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)) ⊗
      hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)) :=
    lift (hoPullback.map (fst _ _) (fst _ _) (fst _ _) (tf _) (tf _))
      (hoPullback.map (snd _ _) (snd _ _) (snd _ _) (ts _) (ts _))
  let e' : hoPullback f₂' g₂' ⟶ hoPullback (f'.app (op ⦋0⦌)) (g'.app (op ⦋0⦌)) ⊗
      hoPullback (f'.app (op ⦋0⦌)) (g'.app (op ⦋0⦌)) :=
    lift (hoPullback.map (fst _ _) (fst _ _) (fst _ _) (tf _) (tf _))
      (hoPullback.map (snd _ _) (snd _ _) (snd _ _) (ts _) (ts _))
  have iso : ∀ {X : SSet.{u}}, IsIso (lift (fst X X) (snd X X)) := fun {X} => by
    rw [lift_fst_snd]
    infer_instance
  have : IsIso e := isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ iso iso iso
  have : IsIso e' := isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ iso iso iso
  have := kanComplex_tensor (hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)))
    (hoPullback (f.app (op ⦋0⦌)) (g.app (op ⦋0⦌)))
  have := kanComplex_tensor (hoPullback (f'.app (op ⦋0⦌)) (g'.app (op ⦋0⦌)))
    (hoPullback (f'.app (op ⦋0⦌)) (g'.app (op ⦋0⦌)))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso e') (isWeakEquivalence_of_isIso e)
    ?_ ?_ ?_ ?_ key.w (endsMap_naturality _).symm).1 key
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [e', Category.assoc, lift_fst, lift_snd] <;>
      refine Eq.trans ?_ (Category.id_comp _).symm <;>
      refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_ <;>
      exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [e, Category.assoc, lift_fst, lift_snd] <;>
      refine Eq.trans ?_ (Category.id_comp _).symm <;>
      refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_ <;>
      exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)
  · let T := hoPullback.map (f := f'.app (op ⦋0⦌)) (g := g'.app (op ⦋0⦌)) (f' := f.app (op ⦋0⦌))
      (g' := g.app (op ⦋0⦌)) (α.app (op ⦋0⦌)) (β.app (op ⦋0⦌)) (γ.app (op ⦋0⦌)) a₁' a₂'
    change _ ≫ e = e' ≫ (T ⊗ₘ T)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc]
      simp only [T]
      rw [hoPullback.map_comp, hoPullback.map_comp]
      exact hoPullback.map_congr _ _ (tf _) (tf _) (tf _)
    · rw [Category.assoc, Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
      simp only [T]
      rw [hoPullback.map_comp, hoPullback.map_comp]
      exact hoPullback.map_congr _ _ (ts _) (ts _) (ts _)

end BraidedDualizability.FramedPart
