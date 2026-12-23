import Canon.Lemmas.Links3.Manifold.FrameLoops
import Canon.Manifold.SpinStructure
import Canon.Published3.Manifold.SpinCohomologyClass

/-!
# Two forms of the spin structures of a manifold

A spin structure on a connected oriented manifold is a homomorphism from the fundamental group of
its frame bundle to `{1, -1}` with the value `-1` on the loops that turn a plane of a frame once
around, or a class in the first cohomology of the frame bundle with coefficients `ℤ/2` whose
restriction to every fibre is not zero. This file gives the bijection between the two.

## Main definition

* `Published3.spinCohomologyEquiv`: the class of a spin structure, as a bijection.
-/

open AlgebraicTopology FundamentalGroup Manifold Module

noncomputable section

namespace Published3

/-- The units of `ℤ` as the elements of `ℤ/2`: the unit `1` is `0` and the unit `-1` is `1`. -/
def signBit : Additive ℤˣ ≃+ ZMod 2 where
  toFun u := if u.toMul = 1 then 0 else 1
  invFun a := .ofMul (if a = 0 then 1 else -1)
  left_inv u := by revert u; decide
  right_inv a := by revert a; decide
  map_add' u v := by revert u v; decide

/-- The first cohomology class with coefficients `ℤ/2` of a homomorphism from the fundamental group
to `{1, -1}`: its value on a loop is `0` where the homomorphism is `1`, and `1` where it is `-1`. -/
def signClass (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    (FundamentalGroup X x →* ℤˣ) ≃ singularCohomologyB (ZMod 2) X (ZMod 2) 1 :=
  (MonoidHom.toAdditive.trans signBit.addMonoidHomCongrRight.toEquiv).trans
    (singularCohomologyOneEquivHom (ZMod 2) X (ZMod 2) x).symm.toEquiv

/-- The value of the class of a homomorphism on a closed curve. -/
theorem evalLoop_signClass {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    (ξ : FundamentalGroup X x →* ℤˣ) {γ : C(Circle, X)} {g : FundamentalGroup X x}
    (hg : RepresentsLoop g γ) :
    singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) (circleLoop γ) (signClass X x ξ) =
      signBit (.ofMul (ξ g)) :=
  singularCohomologyB.evalLoop_circleLoop _ hg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}

/-- The class of a homomorphism has a non-zero restriction to the fibre through a frame exactly when
the value of the homomorphism on a turn of a plane of the frame is `-1`. -/
theorem map_signClass_ne_zero_iff [ConnectedSpace M] [PathConnectedSpace (OrientedFrameBundle o)]
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) {p : OrientedFrameBundle o}
    {i j : Fin (finrank ℝ E)} {hij : i ≠ j} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : RepresentsLoop g (OrientedFrameBundle.rotationLoop p i j hij)) :
    singularCohomologyB.map (ZMod 2) (ZMod 2) 1
        (frameFibreInclusion o (OrientedFrameBundle.proj p))
        (signClass (OrientedFrameBundle o) p₀ ξ) ≠ 0 ↔ ξ g = -1 := by
  constructor
  · refine fun h => (Int.units_eq_one_or _).resolve_left fun h1 => h ?_
    refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero _ _ _ _ fun x γ => ?_
    obtain ⟨c, hc⟩ := exists_circleMap (γ.map (frameFibreInclusion o _).continuous)
    obtain ⟨r⟩ := OrientedFrameBundle.joined x.1 p₀
    have h2 : ∀ z, OrientedFrameBundle.proj (c z) = OrientedFrameBundle.proj p := fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      rw [hc]
      exact (γ t).2
    rw [singularCohomologyB.evalLoop_map]
    refine (singularCohomologyB.evalLoop_equivHom_symm p₀ _ _ r).trans
      (congrArg (fun u => signBit (.ofMul u)) (?_ : ξ _ = 1))
    refine OrientedFrameBundle.apply_eq_one_of_fibre (fun q k l hkl g' hg' => ?_)
      (fun z => (h2 z).trans (h2 1).symm)
      ((representsLoop_mulEquivOfPath_iff r).2 (representsLoop_fromPath _ c hc))
    rw [← h1]
    exact OrientedFrameBundle.apply_eq_of_rotationLoop ξ hg' hg
  · intro h hx
    have h1 := evalLoop_signClass ξ hg
    let L : C(Circle, {q : OrientedFrameBundle o // OrientedFrameBundle.proj q =
        OrientedFrameBundle.proj p}) :=
      ⟨fun z => ⟨OrientedFrameBundle.rotationLoop p i j hij z, rfl⟩,
        (OrientedFrameBundle.rotationLoop p i j hij).continuous.subtype_mk _⟩
    have h2 := singularCohomologyB.evalLoop_map (R := ZMod 2) (A := ZMod 2)
      (frameFibreInclusion o (OrientedFrameBundle.proj p)) (circleLoop L)
      (signClass (OrientedFrameBundle o) p₀ ξ)
    rw [hx, map_zero] at h2
    rw [h] at h1
    exact absurd (h2.trans h1) (by decide)

/-- In dimension at least two, a homomorphism is a spin structure exactly when its class is. -/
theorem isSpinClass_iff [ConnectedSpace M] [PathConnectedSpace (OrientedFrameBundle o)]
    (hn : 2 ≤ finrank ℝ E) (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) :
    IsSpinClass ξ ↔ IsSpinCohomologyClass (signClass (OrientedFrameBundle o) p₀ ξ) := by
  have h01 : (⟨0, by omega⟩ : Fin (finrank ℝ E)) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨fun hξ x => ?_, fun h p i j hij g hg => (map_signClass_ne_zero_iff ξ hg).1 (h _)⟩
  obtain ⟨p, rfl⟩ : ∃ p : OrientedFrameBundle o, OrientedFrameBundle.proj p = x := by
    have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
    obtain ⟨γ⟩ := PathConnectedSpace.joined (OrientedFrameBundle.proj p₀) x
    obtain ⟨ℓ, -, hℓ⟩ := OrientedFrameBundle.exists_lift o γ.toContinuousMap p₀ γ.source.symm
    exact ⟨ℓ 1, (hℓ 1).trans γ.target⟩
  obtain ⟨g, hg⟩ := exists_representsLoop p₀ (OrientedFrameBundle.rotationLoop p _ _ h01)
  exact (map_signClass_ne_zero_iff ξ hg).2 (hξ p _ _ h01 g hg)

/-- The **cohomology class of a spin structure**, for a connected oriented manifold of dimension at
least two: the bijection from the spin structures in the form of homomorphisms, from the fundamental
group of the frame bundle to `{1, -1}`, to those in the form of cohomology classes with coefficients
`ℤ/2`. The value of the class on a loop of frames is `1` where the homomorphism is `-1`, and `0`
where it is `1`.

Original citation: Lawson, Michelsohn, Spin geometry.
See more: standard notion (Milnor, Spin structures on manifolds; Redden, String structures and canonical
3-forms, arXiv:0912.2086, Proposition 2.11 and the remark after it (Section 2.1)) -/
def spinCohomologyEquiv [ConnectedSpace M] (hn : 2 ≤ finrank ℝ E) (p₀ : OrientedFrameBundle o) :
    SpinStructureB o p₀ ≃
      {w : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1 //
        IsSpinCohomologyClass w} :=
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  (signClass (OrientedFrameBundle o) p₀).subtypeEquiv (isSpinClass_iff hn)

end Published3
