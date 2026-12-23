import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CircleProduct
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# The Euler characteristic of a space from its reduced homology

The rank condition `HasEulerChar` computes `eulerCharacteristic`: in degree zero both count the
path components.

## Main results

* `HasEulerChar.eulerCharacteristic_eq`.
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- In positive degree a point added to a space leaves the homology as it is. -/
theorem rank_reducedHomology_addPoint_succ (n : ℕ) :
    Module.rank ℤ (ReducedHomology (X ⊕ Unit) (n + 1)) =
      Module.rank ℤ (singularHomology (n + 1) X) := by
  let i : X ≃ₜ range (Sum.inl : X → X ⊕ Unit) := IsEmbedding.inl.toHomeomorph
  let j : Unit ≃ₜ range (Sum.inr : Unit → X ⊕ Unit) := IsEmbedding.inr.toHomeomorph
  have : Subsingleton (ReducedHomology Unit (n + 1)) :=
    subsingleton_reducedHomology_of_contractible
  have hj : Subsingleton (ReducedHomology (range (Sum.inr : Unit → X ⊕ Unit)) (n + 1)) :=
    (reducedEquivOfHomotopyEquiv j.symm.toHomotopyEquiv (n + 1)).injective.subsingleton
  have hd : Disjoint (range (Sum.inl : X → X ⊕ Unit)) (range Sum.inr) :=
    isCompl_range_inl_range_inr.disjoint
  let f := reducedMap (subtypeInclusion (range (Sum.inl : X → X ⊕ Unit))) (n + 1)
  have hf : Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun u hu => ?_, fun x => ?_⟩
    · exact eq_zero_of_add_eq_zero_of_disjoint (v := 0) isOpen_range_inl isOpen_range_inr
        range_inl_union_range_inr hd (by rwa [map_zero, add_zero])
    · obtain ⟨u, v, huv⟩ := exists_eq_add_of_disjoint isOpen_range_inl isOpen_range_inr
        range_inl_union_range_inr hd x
      exact ⟨u, by rwa [Subsingleton.elim v 0, map_zero, add_zero] at huv⟩
  rw [← (AddEquiv.ofBijective f hf).toIntLinearEquiv.rank_eq,
    ← (reducedEquivOfHomotopyEquiv i.toHomotopyEquiv (n + 1)).toIntLinearEquiv.rank_eq,
    (reducedHomologyEquiv X n).toIntLinearEquiv.rank_eq]

/-- With a point added, reduced homology in degree zero counts the path components. -/
theorem rank_reducedHomology_addPoint :
    Module.rank ℤ (ReducedHomology (X ⊕ Unit) 0) = Cardinal.mk (ZerothHomotopy X) := by
  classical
  let dirac : X ⊕ Unit → singularChains (X ⊕ Unit) 0 := fun p =>
    SingularSimplex.toChain (ContinuousMap.const _ p : SingularSimplex (X ⊕ Unit) 0)
  have hdirac : ∀ σ : SingularSimplex (X ⊕ Unit) 0, σ.toChain = dirac (σ (stdSimplex.vertex 0)) :=
    fun σ => congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _))
  let comp : X ⊕ Unit → (ZerothHomotopy X →₀ ℤ) :=
    Sum.elim (fun x => Finsupp.single (Quotient.mk (pathSetoid X) x) 1) fun _ => 0
  have hcomp : ∀ {p q}, Joined p q → comp p = comp q := by
    rintro (x | u) (y | v) h
    · have hxy : Joined x y := h.map
        (show Continuous (Sum.elim id fun _ : Unit => x) from
          continuous_id.sumElim continuous_const)
      exact congrArg (Finsupp.single · 1) (Quotient.sound hxy)
    · obtain ⟨γ⟩ := h.map (continuous_const.sumElim continuous_const :
        Continuous (Sum.elim (fun _ : X => true) fun _ : Unit => false))
      have hγ := PreconnectedSpace.constant (α := unitInterval) inferInstance γ.continuous
        (x := 0) (y := 1)
      rw [γ.source, γ.target] at hγ
      simp at hγ
    · obtain ⟨γ⟩ := h.map (continuous_const.sumElim continuous_const :
        Continuous (Sum.elim (fun _ : X => true) fun _ : Unit => false))
      have hγ := PreconnectedSpace.constant (α := unitInterval) inferInstance γ.continuous
        (x := 0) (y := 1)
      rw [γ.source, γ.target] at hγ
      simp at hγ
    · rfl
  let proj : singularChains (X ⊕ Unit) 0 →+ (ZerothHomotopy X →₀ ℤ) :=
    evalChain fun σ => comp (σ (stdSimplex.vertex 0))
  have hproj : ∀ p, proj (dirac p) = comp p := fun p => evalChain_toChain _ _
  let lift : (ZerothHomotopy X →₀ ℤ) →+ singularChains (X ⊕ Unit) 0 :=
    Finsupp.liftAddHom fun z => zmultiplesHom _ (dirac (.inl z.out) - dirac (.inr ()))
  have hlift : ∀ z n, lift (Finsupp.single z n) = n • (dirac (.inl z.out) - dirac (.inr ())) :=
    fun z n => by simp [lift]
  have hεlift : ∀ a, chainAugmentation (X ⊕ Unit) (lift a) = 0 := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single z n => simp [hlift, dirac]
  have hbd : ∀ c, proj (singularBoundary (X ⊕ Unit) 0 c) = 0 := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := proj.comp (singularBoundary (X ⊕ Unit) 0)) (g := 0) fun σ => by
      have hJ : ∀ s t, Joined (σ s) (σ t) := fun s t =>
        (((convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩).joinedIn
          s.1 s.2 t.1 t.2).joined_subtype.map σ.continuous
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, Fin.sum_univ_two,
        map_zsmul, map_zsmul, hdirac, hdirac (σ.face _), hproj, hproj]
      simp only [SingularSimplex.face, ContinuousMap.comp_apply]
      rw [hcomp (hJ _ (stdSimplex.vertex 0))]
      simp [hcomp (hJ _ (stdSimplex.vertex 0))]) c
  have hhom : ∀ c, ∃ w, singularBoundary (X ⊕ Unit) 0 w =
      c - lift (proj c) - chainAugmentation (X ⊕ Unit) c • dirac (.inr ()) := by
    intro c
    refine chainsOf_le (H := (singularBoundary (X ⊕ Unit) 0).range.comap
      (AddMonoidHom.id _ - lift.comp proj -
        (zmultiplesHom _ (dirac (.inr ()))).comp (chainAugmentation (X ⊕ Unit)))) (fun σ _ => ?_)
      (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
    simp only [AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, chainAugmentation_toChain,
      one_zsmul]
    rw [hdirac σ, hproj]
    rcases σ (stdSimplex.vertex 0) with x | u
    · obtain ⟨γ⟩ := (Quotient.mk_out (s := pathSetoid X) x : Joined _ x).map
        (continuous_inl : Continuous (Sum.inl : X → X ⊕ Unit))
      refine ⟨(pathSimplex γ.toContinuousMap).toChain, ?_⟩
      rw [singularBoundary_pathSimplex, show lift (comp (.inl x)) =
        dirac (.inl (Quotient.mk (pathSetoid X) x).out) - dirac (.inr ()) from
          (hlift _ 1).trans (one_zsmul _)]
      simp [dirac]
      abel
    · exact ⟨0, by simp [comp, dirac]⟩
  let e : ReducedHomology (X ⊕ Unit) 0 ≃+ (ZerothHomotopy X →₀ ℤ) :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift (reducedBoundaries _ 0) (proj.comp (reducedCycles _ 0).subtype)
        fun z hz => by
          obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 hz
          exact (congrArg proj hw).symm.trans (hbd w))
      ⟨(injective_iff_map_eq_zero _).2 fun a ha => by
        obtain ⟨z, rfl⟩ := reducedClass_surjective a
        obtain ⟨w, hw⟩ := hhom z.1
        rw [show proj z.1 = 0 from ha, map_zero, sub_zero,
          show chainAugmentation _ z.1 = 0 from z.2, zero_smul, sub_zero] at hw
        exact reducedClass_eq_zero.2 ⟨w, hw⟩,
      fun a => ⟨reducedClass ⟨lift a, hεlift a⟩, by
        show proj (lift a) = a
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | single z n =>
          rw [hlift, map_zsmul, map_sub, hproj, hproj]
          show n • (Finsupp.single (Quotient.mk (pathSetoid X) z.out) (1 : ℤ) - 0) = _
          rw [show Quotient.mk (pathSetoid X) z.out = z from Quotient.out_eq z, sub_zero]
          exact (Finsupp.smul_single n z 1).trans (congrArg _ (mul_one n))⟩⟩
  rw [e.toIntLinearEquiv.rank_eq, rank_finsupp_self']

/-- For a path connected space with a point added, reduced homology in degree zero is infinite
cyclic. -/
theorem rank_reducedHomology_addPoint_zero [PathConnectedSpace X] :
    Module.rank ℤ (ReducedHomology (X ⊕ Unit) 0) = 1 := by
  rw [rank_reducedHomology_addPoint]
  have h := pathConnectedSpace_iff_zerothHomotopy.1 ‹PathConnectedSpace X›
  have : Nonempty (ZerothHomotopy X) := h.1
  have : Subsingleton (ZerothHomotopy X) := h.2
  exact Cardinal.eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- The Euler characteristic of a space is the one that the ranks of its homology with a point
added give. -/
theorem HasEulerChar.eulerCharacteristic_eq {χ : ℤ}
    (h : HasEulerChar X χ) : eulerCharacteristic X = χ := by
  obtain ⟨r, N, hr, hN, rfl⟩ := h
  have hb : ∀ n, (bettiNumber ℚ n X).toNat = r n := by
    rintro (_ | n)
    · rw [toNat_bettiNumber_rat, Module.finrank,
        show Module.rank ℤ (singularHomology 0 X) = Cardinal.mk (ZerothHomotopy X) from
          rank_singularHomology_zero (X := X) ℤ, ← rank_reducedHomology_addPoint, hr]
      simp
    · rw [toNat_bettiNumber_rat, Module.finrank, ← rank_reducedHomology_addPoint_succ, hr]
      simp
  rw [eulerCharacteristic_eq_finsum, finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
  · exact Finset.sum_congr rfl fun n _ => by rw [hb]
  · intro n hn
    by_contra h'
    simp only [Finset.coe_range, mem_Iio, not_lt] at h'
    exact hn (by simp [hb, hN n h'])

end Canon

end
