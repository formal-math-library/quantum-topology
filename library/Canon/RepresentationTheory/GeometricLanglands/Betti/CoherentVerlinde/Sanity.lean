import Canon.DerivedGeometry.ClassifyingStack.Sanity
import Canon.DerivedGeometry.DG.Perfect.Sanity
import Canon.DerivedGeometry.SupportedCoherent.Sanity
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineLine
import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.RepresentationTheory.GeometricLanglands.Betti.CoherentVerlinde
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the coherent Verlinde category

* The point of the stack of local systems given by a commuting pair `(a, b)` has the monodromies `a`
  and `b` along the two loops.
* The support of the structure sheaf is everything and that of the zero sheaf is empty.
* For a finite group all coherent sheaves are objects.  For the trivial group the structure sheaf is
  one of them.
* For the multiplicative group the structure sheaf is not an object, as its support is not proper
  over the second loop.
-/

namespace ComplementaryLemmas.TorusSheaves

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.GroundModules
  DerivedGeometry.SupportedCoherentSanity AlgebraicGeometry

attribute [local instance] classicalTopology

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Z : Prestack ℂ}
  {η : classifyingPoints ℂ H ⟶ Z.obj}

/-- A sheaf is an object exactly when it is coherent and its support is proper over the second
loop. -/
theorem mem_coherentVerlinde_iff (h : IsClassifyingStack ℂ H η)
    (F : (Prestack.QCoh (torusLocalSystems Z) : SSet.{1}) _⦋0⦌) :
    F ∈ (coherentVerlinde h).obj (op ⦋0⦌) ↔
      F ∈ (Prestack.supportedCoherent (torusLocalSystems Z) ⊤).obj (op ⦋0⦌) ∧
        IsProperOverSecondLoop _ (support η F) :=
  and_congr_right fun _ => InfinityCat.vertex_mem_fullSubcomplex_iff _

/-- The two loops of the torus have the monodromies `a` and `b` on the local system of `(a, b)`. -/
theorem monodromy_loops (a b : HopfAlgebra.Points ℂ H ℂ) (h : Commute a b)
    {x : ActionCategory (Multiplicative (ℤ × ℤ)) PUnit.{2}} (m n : x ⟶ x)
    (hm : m.val = .ofAdd (1, 0)) (hn : n.val = .ofAdd (0, 1)) :
    ((monodromy ⟨(a, b), h⟩).map m).elem = a ∧ ((monodromy ⟨(a, b), h⟩).map n).elem = b := by
  change a ^ m.val.toAdd.1 * b ^ m.val.toAdd.2 = a ∧ a ^ n.val.toAdd.1 * b ^ n.val.toAdd.2 = b
  simp [hm, hn]

/-- The complex points of the stack of local systems lie over the complex numbers. -/
theorem proj_complexPoint (z : commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :
    (torusLocalSystems Z).proj.app _ (complexPoint η z) =
      (animatedAlgebras.ofAlgebraFunctor ℂ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of ℂ ℂ)) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (Over.w (InfinityCat.fibrewisePower.lift _ _))).trans
      (SSet.yonedaEquiv_const _))

/-- The module of rank one over the complex numbers is not zero. -/
theorem not_homologyVanishes_line :
    ¬ (freeModule ℂ PUnit.{1}).toDGModule.HomologyVanishes 0 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : (freeModule ℂ PUnit.{1}).toDGModule.carrier,
      x = (Finsupp.single PUnit.unit (1 : ℂ) : PUnit.{1} →₀ ℂ) := ⟨_, rfl⟩
  have hc : x ∈ (freeModule ℂ PUnit.{1}).toDGModule.cycles 0 := hx ▸
    ⟨(freeModule ℂ PUnit.{1}).single_mem (m := 0) (by simp [groundDeg]) (by simp [freeModule]),
      d_eq_zero ℂ _ _⟩
  obtain ⟨y, -, hy⟩ := h hc
  rw [d_eq_zero ℂ] at hy
  exact one_ne_zero (Finsupp.single_eq_zero.1 (hx.symm.trans hy.symm))

/-- The support of the structure sheaf is everything. -/
theorem support_structureSheaf :
    support η (freeSheaf (torusLocalSystems Z) PUnit.{1}) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨σ, hσ, hσa⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (torusLocalSystems Z).property (𝟙 _) (isStronglyInitial_ofAlgebraFunctor_ground ℂ)
    (complexPoint η z) (proj_complexPoint z)
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := ℂ)
  refine ⟨⟨(σ.app _ ((toAnimated ℂ).app _ (algebraVertex (ground ℂ))), algebraVertex (ground ℂ)),
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) _⟩, ⟨hσa ▸ e.map σ⟩,
    ⟨0, Nat.one_pos⟩, 0, not_homologyVanishes_line⟩

/-- So there are sheaves that are supported everywhere. -/
theorem exists_support_eq_univ :
    ∃ F : (Prestack.QCoh (torusLocalSystems Z) : SSet.{1}) _⦋0⦌, support η F = Set.univ :=
  ⟨_, support_structureSheaf⟩

/-- The support of the zero sheaf is empty. -/
theorem support_zeroSheaf :
    support η (freeSheaf (torusLocalSystems Z) PEmpty.{1}) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z ⟨y, _, a, n, h⟩ => h fun x _ => ?_
  have : Subsingleton ((tupleOf (Prestack.sectionValue _ (freeSheaf (torusLocalSystems Z)
      PEmpty.{1}) y)).obj a).toDGModule.carrier :=
    inferInstanceAs (Subsingleton (PEmpty.{1} →₀ _))
  exact Subsingleton.elim 0 x ▸ zero_mem _

/-- The values of regular functions at a point are continuous. -/
theorem continuous_eval (f : H) :
    Continuous fun g : HopfAlgebra.Points ℂ H ℂ => g.val.ofConv f :=
  (continuous_apply f).comp continuous_induced_dom

/-- The classical topology is Hausdorff. -/
theorem t2Space_points : T2Space (HopfAlgebra.Points ℂ H ℂ) :=
  T2Space.of_injective_continuous (f := fun g (f : H) => g.val.ofConv f)
    (fun _ _ h => Units.ext (WithConv.ofConv_injective (AlgHom.ext (congrFun h))))
    continuous_induced_dom

/-- Example: for a finite group `Ǧ`, such as the trivial one, all coherent sheaves are objects. -/
theorem coherentVerlinde_of_finite [Module.Finite ℂ H] (h : IsClassifyingStack ℂ H η) :
    coherentVerlinde h = Prestack.supportedCoherent (torusLocalSystems Z) ⊤ := by
  have := t2Space_points (H := H)
  have : Finite (HopfAlgebra.Points ℂ H ℂ) :=
    .of_injective (fun g => (g.val.ofConv : H →ₐ[ℂ] ℂ))
      fun _ _ h => Units.ext (WithConv.ofConv_injective h)
  refine inf_eq_left.2 fun _ _ _ v => ?_
  exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).isProperMap

/-- The trivial group has one local system on the torus: their stack is the point. -/
theorem isIso_proj_torusLocalSystems_point :
    IsIso (torusLocalSystems (Prestack.point ℂ)).proj := by
  have : IsIso ((ihom torus).map (Prestack.point ℂ).obj.hom) :=
    inferInstanceAs (IsIso ((ihom torus).map (𝟙 _)))
  exact inferInstanceAs
    (IsIso (Limits.pullback.snd ((ihom torus).map (Prestack.point ℂ).obj.hom) _))

/-- A structure sheaf is perfect. -/
theorem isPerfectObject_structureSheaf (Y : Prestack ℂ) :
    Y.IsPerfectObject (freeSheaf Y PUnit.{1}) := fun y _ =>
  have : Finite (SemifreeModule.free (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1.obj
    fun _ : PUnit.{1} => (0 : ℤ)).basis := inferInstanceAs (Finite PUnit.{1})
  PerfectSanity.isPerfect_toDGModule (SemifreeModule.free
    (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1.obj fun _ : PUnit.{1} => (0 : ℤ))

/-- Example: for the trivial group the structure sheaf is an object, which is not zero. -/
theorem structureSheaf_mem_trivial :
    freeSheaf (torusLocalSystems (Prestack.point ℂ)) PUnit.{1} ∈ (coherentVerlinde
      (ClassifyingStackSanity.isClassifyingStack_point ℂ)).obj (op ⦋0⦌) := by
  let Y := torusLocalSystems (Prestack.point ℂ)
  have := isIso_proj_torusLocalSystems_point
  rw [coherentVerlinde_of_finite]
  let a := (toAnimated ℂ).app (op ⦋0⦌) (algebraVertex (groundSemifree ℂ))
  obtain ⟨b, hb⟩ : ∃ b, Y.proj.app (op ⦋0⦌) b = a :=
    ⟨(inv Y.proj).app _ a, ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id Y.proj) (op ⦋0⦌)) a⟩
  let x : (Prestack.dgPoints Y : SSet.{1}) _⦋0⦌ := ⟨(b, algebraVertex (groundSemifree ℂ)), hb⟩
  have hx : InfinityCat.IsStronglyInitial b :=
    InfinityCat.IsStronglyInitial.of_trivialFibrations (φ := Y.proj)
      (MorphismProperty.of_isIso (MorphismProperty.rlp _) Y.proj)
      (hb ▸ isStronglyInitial_toAnimated_ground ℂ)
  refine Prestack.mem_supportedCoherent_of_isPerfectObject (fun y => ?_)
    (fun _ _ _ => Set.mem_univ _) (isPerfectObject_structureSheaf Y)
  obtain ⟨e⟩ := ((SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst
    Y).isStronglyInitial_of_app (x := x) hx).nonempty_edge y.1
  obtain ⟨hft, hqs⟩ := Prestack.finiteType_isQuasiSmooth_of_edge e
    ((Prestack.isSmoothPoint_of_mem_smoothPoints y).isSmooth_of_isStronglyInitial hx
      (e.map (Prestack.dgPoints.point Y)))
    ⟨.of_surjective (Algebra.ofId ℂ _)
      Prestack.bijective_algebraMap_zeroHomology_groundAlgebra.2,
      isQuasiSmoothAlgebra_groundSemifree ℂ⟩
  exact ⟨hft.isNoetherianRing ℂ _,
    Prestack.isCoherent_self_of_isQuasiSmoothAlgebra hft hqs⟩

open AddMonoidAlgebra in
/-- For the multiplicative group the set of all pairs is not proper over the second loop. -/
theorem not_isProperOverSecondLoop_univ_torus :
    ¬ IsProperOverSecondLoop (HopfAlgebra.Points ℂ (AddMonoidAlgebra ℂ ℤ) ℂ) Set.univ := by
  have := t2Space_points (H := AddMonoidAlgebra ℂ ℤ)
  intro h
  let f (z : (Set.univ : Set (commutingPairs
    (HopfAlgebra.Points ℂ (AddMonoidAlgebra ℂ ℤ) ℂ)))) : ℂ := z.1.1.1.val.ofConv (single 1 1)
  have hf : Continuous f := (continuous_eval _).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨C, hC⟩ := ((h.isCompact_preimage (isCompact_singleton (x := 1))).image
    hf).isBounded.exists_norm_le
  let c : ℂˣ := Units.mk0 ((|C| + 1 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (by positivity))
  let a : HopfAlgebra.Points ℂ (AddMonoidAlgebra ℂ ℤ) ℂ := HopfAlgebra.Points.ofAlgHom ℂ _
    (lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ c)))
  have ha : a.val.ofConv (single 1 1) = c := by
    change lift ℂ ℂ ℤ _ (single (1 : ℤ) (1 : ℂ)) = c
    rw [lift_single]
    simp
  have h1 := hC _ ⟨⟨⟨(a, 1), Commute.one_right a⟩, trivial⟩, rfl, rfl⟩
  change ‖a.val.ofConv (single 1 1)‖ ≤ C at h1
  rw [ha, Units.val_mk0, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  exact (lt_add_one C).not_ge ((add_le_add_left (le_abs_self C) 1).trans h1)

/-- So for the multiplicative group the structure sheaf is not an object. -/
theorem structureSheaf_notMem_torus {Z : Prestack ℂ}
    {η : classifyingPoints ℂ (AddMonoidAlgebra ℂ ℤ) ⟶ Z.obj} (h : IsClassifyingStack ℂ _ η) :
    freeSheaf (torusLocalSystems Z) PUnit.{1} ∉ (coherentVerlinde h).obj (op ⦋0⦌) := fun hF =>
  not_isProperOverSecondLoop_univ_torus
    (support_structureSheaf (η := η) ▸ ((mem_coherentVerlinde_iff h _).1 hF).2)

end ComplementaryLemmas.TorusSheaves
