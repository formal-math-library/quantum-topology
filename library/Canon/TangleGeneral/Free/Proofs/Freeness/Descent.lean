import Canon.TangleGeneral.Free.Proofs.Freeness.Ulift.Arrows
import Canon.TangleGeneral.Assembly.Proofs.Targets
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Small targets for tangles come from the small universe

A diagram of spaces of a larger universe with small sets of simplices is a lifted diagram.  The
lift reflects the conditions on a target for tangles, so a small target is the lift of a target.

## Main results

* `TangleGeneral.Freeness.admitsAdjoints_of_uliftFunctor`
* `TangleGeneral.Freeness.exists_isTangleTarget_iso_ulift`
-/

universe u w v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Freeness

/-- A diagram of spaces with small sets of simplices is a lifted diagram. -/
theorem exists_iso_comp_uliftFunctor {C : Type w} [Category.{v} C] (W : C ⥤ SSet.{u})
    (hW : ∀ c m, Small.{0} ((W.obj c).obj m)) :
    ∃ Z : C ⥤ SSet.{0}, Nonempty (Z ⋙ SSet.uliftFunctor.{u} ≅ W) := by
  choose K e using fun c ↦ CobordismGeneral.Localisation.exists_iso_ulift (W.obj c) (hW c)
  let i := fun c ↦ (e c).some
  let Z : C ⥤ SSet.{0} :=
    { obj := K
      map := fun {c d} f ↦
        uliftFunctorFullyFaithful.{u}.preimage ((i c).hom ≫ W.map f ≫ (i d).inv)
      map_id := fun c ↦ uliftFunctorFullyFaithful.{u}.map_injective (by simp)
      map_comp := fun f g ↦ uliftFunctorFullyFaithful.{u}.map_injective (by simp) }
  exact ⟨Z, ⟨NatIso.ofComponents i fun f ↦ by simp [Z]⟩⟩

section Adjoints

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- A bisimplicial space, lifted. -/
abbrev uliftBisimplicial : SimplicialObject (SimplicialObject SSet.{u}) :=
  Y ⋙ (SimplicialObject.whiskering _ _).obj SSet.uliftFunctor.{u}

/-- The lift reflects horizontal composition. -/
theorem isHorizontalComposite_of_ulift {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {a b c : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite (uliftBisimplicial.{u} Y) (ULift.up s) (ULift.up t)
      (uliftArrow a) (uliftArrow b) (uliftArrow c)) :
    AdmitsAdjoints.IsHorizontalComposite Y s t a b c := by
  obtain ⟨W, hs, ht, h₂, h₀, h₁⟩ := h
  obtain ⟨W, rfl⟩ := bijective_uliftArrow.{u}.2 W
  exact ⟨W, congrArg ULift.down hs, congrArg ULift.down ht,
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₂),
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₀),
    bijective_uliftArrow.{u}.1 ((uliftArrow_map _ _).trans h₁)⟩

/-- The lift reflects the simplices presenting adjunctions. -/
theorem isAdjunctionCell_of_ulift {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell (uliftBisimplicial.{u} Y) (ULift.up ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y ω := by
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    hηr, hrε, hlη, hεl, ⟨z, hz, hzT⟩, ⟨z', hz', hzT'⟩⟩ := h
  obtain ⟨T, rfl⟩ := bijective_uliftArrow.{u}.2 T
  obtain ⟨T', rfl⟩ := bijective_uliftArrow.{u}.2 T'
  obtain ⟨η, rfl⟩ := bijective_uliftArrow.{u}.2 η
  obtain ⟨ε, rfl⟩ := bijective_uliftArrow.{u}.2 ε
  obtain ⟨η', rfl⟩ := bijective_uliftArrow.{u}.2 η'
  obtain ⟨ε', rfl⟩ := bijective_uliftArrow.{u}.2 ε'
  obtain ⟨lη, rfl⟩ := bijective_uliftArrow.{u}.2 lη
  obtain ⟨εl, rfl⟩ := bijective_uliftArrow.{u}.2 εl
  obtain ⟨ηr, rfl⟩ := bijective_uliftArrow.{u}.2 ηr
  obtain ⟨rε, rfl⟩ := bijective_uliftArrow.{u}.2 rε
  obtain ⟨z, rfl⟩ := bijective_uliftArrow.{u}.2 z
  obtain ⟨z', rfl⟩ := bijective_uliftArrow.{u}.2 z'
  refine ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, congrArg ULift.down hTs, congrArg ULift.down hTt,
    ?_, ?_, congrArg ULift.down hηs, congrArg ULift.down hηt, congrArg ULift.down hεs,
    congrArg ULift.down hεt, ?_, ?_, isHorizontalComposite_of_ulift.{u} Y ?_,
    isHorizontalComposite_of_ulift.{u} Y ?_, isHorizontalComposite_of_ulift.{u} Y ?_,
    isHorizontalComposite_of_ulift.{u} Y ?_,
    ⟨z, (isComposite_uliftArrow_iff _ _ _).1 hz, ?_⟩,
    ⟨z', (isComposite_uliftArrow_iff _ _ _).1 hz', ?_⟩⟩
  all_goals try refine (isComposite_uliftArrow_iff.{u} _ _ _).1 ?_
  all_goals simp only [uliftArrow_map, uliftArrow_id]
  all_goals assumption

/-- The lift reflects adjoint pairs. -/
theorem isAdjointPair_of_ulift {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair (uliftBisimplicial.{u} Y) (ULift.up l) (ULift.up r)) :
    AdmitsAdjoints.IsAdjointPair Y l r := by
  obtain ⟨⟨ω⟩, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  obtain ⟨e, rfl⟩ := bijective_uliftArrow.{u}.2 e
  obtain ⟨e', rfl⟩ := bijective_uliftArrow.{u}.2 e'
  exact ⟨ω, isAdjunctionCell_of_ulift Y hω,
    ⟨e, (isIso_uliftArrow_iff e).1 he, congrArg ULift.down hes, congrArg ULift.down het⟩,
    ⟨e', (isIso_uliftArrow_iff e').1 he', congrArg ULift.down hes', congrArg ULift.down het'⟩⟩

variable {N : ℕ} {j : ℕ}

/-- Adjoints pass to isomorphic diagrams. -/
theorem admitsAdjoints_of_iso {X X' : NUpleSimplicialSpace.{u} N} (e : X ≅ X')
    (h : AdmitsAdjoints j X) : AdmitsAdjoints j X' := by
  let c : X.cells j ≅ X'.cells j :=
    Functor.curry.mapIso (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ e))
  intro f
  obtain ⟨⟨l, hl⟩, r, hr⟩ := h (((c.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  have hf : ((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((c.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = f :=
    congrArg (fun t : X'.cells j ⟶ X'.cells j ↦
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) c.inv_hom_id
  refine ⟨⟨((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l, ?_⟩,
    ⟨((c.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r, ?_⟩⟩
  · have := exists_simplex_edges_map c.hom (fun _ hω ↦ UnitCounitCell.map c.hom hω) 1 2 2 3 _ _ hl
    rwa [hf] at this
  · have := exists_simplex_edges_map c.hom (fun _ hω ↦ UnitCounitCell.map c.hom hω) 1 2 2 3 _ _ hr
    rwa [hf] at this

/-- The lift to a larger universe reflects adjoints. -/
theorem admitsAdjoints_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (h : AdmitsAdjoints j (Z ⋙ SSet.uliftFunctor.{u})) : AdmitsAdjoints j Z := fun f ↦ by
  obtain ⟨⟨⟨l⟩, hl⟩, ⟨r⟩, hr⟩ := h (ULift.up f)
  exact ⟨⟨l, isAdjointPair_of_ulift.{u} _ hl⟩, ⟨r, isAdjointPair_of_ulift.{u} _ hr⟩⟩

end Adjoints

variable {N : ℕ}

/-- The lift to a larger universe reflects the `n`-fold Segal condition. -/
theorem isNFoldSegal_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N}
    (hZ : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (Z.obj (op S)))
    (h : IsNFoldSegal (Z ⋙ SSet.uliftFunctor.{u})) : IsNFoldSegal Z :=
  ⟨fun i k ↦ isSegalSpace_of_uliftFunctor (fun _ ↦ hZ _) (h.1 i k),
    fun i k l ↦ isWeakEquivalence_of_uliftFunctor_map.{u} (h.2 i k l)⟩

/-- The lift to a larger universe reflects completeness in a direction. -/
theorem satisfiesCSS_of_uliftFunctor {Z : NUpleSimplicialSpace.{0} N} {i : Fin N}
    (hZ : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (Z.obj (op S)))
    (h : SatisfiesCSS (Z ⋙ SSet.uliftFunctor.{u}) i) : SatisfiesCSS Z i :=
  fun k ↦ isCompleteSegalSpace_of_uliftFunctor (fun _ ↦ hZ _) (h k)

/-- A small diagram of a larger universe with the properties of a target for tangles, and with
contractible levels in front, is the lift of such a target. -/
theorem exists_isTangleTarget_iso_ulift {k : ℕ} {W : NUpleSimplicialSpace.{u} N}
    (hW : ∀ K m, Small.{0} ((W.obj K).obj m)) (hS : IsNFoldSegal W)
    (hK : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (W.obj (op S)))
    (hc : ∀ i : Fin N, k ≤ (i : ℕ) → SatisfiesCSS W i)
    (hA : ∀ j, k ≤ j → j < N → AdmitsAdjoints j W)
    (h0 : ∀ S : Fin N → SimplexCategory, (∀ a, S a = ⦋0⦌ ∨ (a : ℕ) < k ∧ S a = ⦋1⦌) →
      (∃ i : Fin N, (i : ℕ) < k ∧ S i = ⦋0⦌) → IsWeakEquivalence (toUnit (W.obj (op S)))) :
    ∃ Z : NUpleSimplicialSpace.{0} N, Nonempty (Z ⋙ SSet.uliftFunctor.{u} ≅ W) ∧
      IsTangleTarget k Z ∧
      ∀ S : Fin N → SimplexCategory, (∀ a, S a = ⦋0⦌ ∨ (a : ℕ) < k ∧ S a = ⦋1⦌) →
        (∃ i : Fin N, (i : ℕ) < k ∧ S i = ⦋0⦌) → IsWeakEquivalence (toUnit (Z.obj (op S))) := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_comp_uliftFunctor W hW
  have hZ : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (Z.obj (op S)) := fun S ↦ by
    have := hK S
    have : SSet.KanComplex (SSet.uliftFunctor.{u}.obj (Z.obj (op S))) :=
      kanComplex_of_isIso (e.hom.app (op S))
    exact kanComplex_of_uliftFunctor.{u} _
  refine ⟨Z, ⟨e⟩, ⟨isNFoldSegal_of_uliftFunctor hZ (hS.of_iso e.symm), hZ,
    fun i hi ↦ satisfiesCSS_of_uliftFunctor hZ ((hc i hi).of_iso e.symm),
    fun j hj hjN ↦ admitsAdjoints_of_uliftFunctor (admitsAdjoints_of_iso e.symm (hA j hj hjN))⟩,
    fun S h₁ h₂ ↦ isWeakEquivalence_toUnit_of_uliftFunctor.{u} ?_⟩
  exact comp_toUnit (e.hom.app (op S)) ▸
    (isWeakEquivalence_of_isIso (e.hom.app (op S))).comp (h0 S h₁ h₂)

end TangleGeneral.Freeness

end
