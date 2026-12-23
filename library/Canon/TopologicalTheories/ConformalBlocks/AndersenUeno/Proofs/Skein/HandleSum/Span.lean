/-
The handles coloured by representatives of all simple classes span.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Bijective

/-!
# Handles with colours of all simple classes span

The theorem that cohandles followed by handles span is stated for the chosen representatives of
the simple classes at the foot of the arc.  The trade of the surgery loop only needs that the
colours at that foot represent every class once, so the handles of any such colours span the
space of the glued surface.

## Main results

* `FarTopology.ConformalBlocks.SkeinHandle.exists_surjective_handle_sum`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Function TensorCat
open BordismPresentation.ModularFunctor

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinHandle

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- **Handles span.**  With colours `V p` at the foot of the arc which represent every simple
class once, the maps of handle cobordisms together are onto the space of the glued surface. -/
theorem exists_surjective_handle_sum (h : IsModular ℂ θ) {I : InvariantData θ} {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {Th : GraphTheory C} (hT : HasInvariantValue I D Th)
    (hq : IsHandleMap G X Y B q (1 / 4)) {l : T.index → C}
    {V V' : TensorCat.SimpleClass C → C} (ψ : ∀ p : TensorCat.SimpleClass C, V p ≅ p.out)
    (φ : ∀ p : TensorCat.SimpleClass C, V p ≅ (V' p)ᘁ)
    {lS : TensorCat.SimpleClass C → S.index → C} (ha : ∀ p, lS p a = V p)
    (hb : ∀ p, lS p b = V' p) (hl : ∀ p j, lS p (G.keep j) = l j) :
    ∃ (W : ∀ p, DecoratedCobordism (X.decorate (lS p)) (Y.decorate l))
      (hW : ∀ p, IsHandle G X Y
        (RibbonDiagramB.coupon (.of (V p, true)) (.of (V' p, false)) (φ p).hom) (W p)),
      ∀ y : Th.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)),
        ∃ x : ∀ p, Th.functor.obj (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C)),
          ∑ p, Th.functor.map (Cob.homMk (S := (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C)))
            (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (W p) (hW p).isAdmissible) (x p) =
              y := by
  classical
  have := h.1.1
  obtain ⟨Z, j₁, j₂, hg⟩ := exists_isGluing (BordismB.reverse B) B
  choose W W' K hW hW' hK hKW using fun p => hq.exists_member hg (ha p) (hb p) (hl p) (φ p).hom
    (φ p).inv
  obtain ⟨x, f, hf⟩ := exists_trade h I hD hT
  obtain ⟨n, p, π, ι, s, hfs, hs⟩ := exists_sum_through_simples f
  -- the simple objects of the decomposition are replaced by the colours
  let π' : ∀ j, x ⟶ V (p j) := fun j => π j ≫ (ψ (p j)).inv
  let ι' : ∀ j, V (p j) ⟶ x := fun j => (ψ (p j)).hom ≫ ι j
  have e : ∀ j, π' j ≫ ι' j = π j ≫ ι j := fun j =>
    (Category.assoc _ _ _).trans (congrArg (π j ≫ ·) (Iso.inv_hom_id_assoc (ψ (p j)) (ι j)))
  have hfs' : f = ∑ j, (π' j ≫ ι' j) ⊗ₘ 𝟙 (𝟙_ C) :=
    hfs.trans (Finset.sum_congr rfl fun j _ => congrArg (· ⊗ₘ 𝟙 (𝟙_ C)) (e j).symm)
  have hs' : ∀ j, ι' j ≫ π' j = s j • 𝟙 (V (p j)) := fun j => by
    calc ((ψ (p j)).hom ≫ ι j) ≫ π j ≫ (ψ (p j)).inv
        = (ψ (p j)).hom ≫ (ι j ≫ π j) ≫ (ψ (p j)).inv := by simp
      _ = _ := by simp [hs j]
  obtain ⟨K₀, hK₀⟩ := hq.exists_spareGraph hg l x
    ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (𝟙_ C, true)) (𝟙 (𝟙_ C))).comp
      (RibbonDiagramB.coupon (.of (𝟙_ C, true)) FreeMonoidalCategory.unit (𝟙 (𝟙_ C))))
  obtain ⟨Kx, hKx⟩ := hq.exists_keepLoopGraph hg l x
  choose L hL using fun p : TensorCat.SimpleClass C => hq.exists_keepLoopGraph hg l (V p)
  obtain ⟨U, hU⟩ := hq.exists_pairMembers hg hK₀ (fun _ : Unit => RibbonDiagramB.coupon
    (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))
    (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) f)
  have hA := fun K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z =>
    hq.isAdmissible_double hg K 0
  have hev : RespectsEval θ Th := hT.respectsEval (θ := θ) h
  refine ⟨W, hW, ?_⟩
  let c : TensorCat.SimpleClass C → ℂ := fun m => ∑ j : Fin n, if p j = m then s j else 0
  let φW : ∀ m, Th.functor.obj (⟨X.decorate (lS m)⟩ : Cob (cobordismLaws C)) →ₗ[ℂ]
      Th.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) := fun m =>
    (Th.functor.map (Cob.homMk (S := (⟨X.decorate (lS m)⟩ : Cob (cobordismLaws C)))
      (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (W m) (hW m).isAdmissible)).hom.hom
  let Φ : (∀ m, Th.functor.obj (⟨X.decorate (lS m)⟩ : Cob (cobordismLaws C))) →ₗ[ℂ]
      Th.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) :=
    ∑ m, φW m ∘ₗ LinearMap.proj m
  suffices hsur : LinearMap.range Φ = ⊤ by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 hsur y
    refine ⟨z, Eq.trans ?_ hz⟩
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  -- the trade takes every filling into the range
  have key : ∀ v, Th.functor.map (Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
      (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) ⟨Z, U (), 0⟩ (hA _)) v ∈
        LinearMap.range Φ := fun v => by
    refine ⟨fun m => c m • Th.functor.map (Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
      (T := (⟨X.decorate (lS m)⟩ : Cob (cobordismLaws C))) (W' m) (hW' m).isAdmissible) v, ?_⟩
    rw [hq.map_pairCoupon_eq_sum hg hA hev hs' hfs' (hU ()) hK₀ hKx (fun j => hL (p j)) v]
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul]
    simp only [c, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    refine congrArg (s j • ·) ?_
    rw [← hq.map_loop_eq_map_pair_iso hg hA hev (φ (p j)) (hL (p j)) (hK (p j)) v, ← hKW (p j)]
    exact (ConcreteCategory.congr_hom (Th.functor.map_comp _ _) v).symm
  refine eq_top_iff.2 ((Th.span ⟨Y.decorate l⟩).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨v, rfl⟩
  obtain ⟨r, hr⟩ := hf hg hq l (U ()) (hU ()) (hA _) v
  have hv : Th.vector v = r • Th.functor.map (Cob.homMk (S := (⟨Y.decorate l⟩ :
      Cob (cobordismLaws C))) (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) ⟨Z, U (), 0⟩ (hA _))
      (Th.vector v) := by
    rw [GraphTheory.map_vector]
    show _ = r • Th.vector _
    conv_lhs => rw [GraphTheory.vector, hr, Linear.comp_smul]
    rfl
  show Th.vector v ∈ _
  rw [hv]
  exact Submodule.smul_mem _ _ (key _)

end FarTopology.ConformalBlocks.SkeinHandle

end
