import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization

/-!
# Acyclicity for the trivial twist

Twisted chains for the trivial twist over the integers are the singular chains, so a path
connected space whose integral homology vanishes in positive degrees is acyclic modulo a point;
by a contraction this holds over every commutative ring. In particular contractible spaces and
convex pieces are, and two nested ones form an acyclic pair.

## Main results

* `Canon.isPointAcyclic_of_subsingleton_singularHomology`
* `Canon.isPointAcyclic_of_contractible`
* `Canon.isRelAcyclic_singleton_of_isPointAcyclic`
* `Canon.hasAcyclicPairs_of_hasFlatBoxes`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {k : ℕ}

/-- The height of a trivial twist is one. -/
lemma trivial_height (σ : SingularSimplex X k) (p : ClosedSimplex k) :
    (EdgeTwist.trivial X R).height σ p = 1 := rfl

/-- An integral chain as a chain with scalars in a ring. -/
def scalarChain (R : Type) [CommRing R] (k : ℕ) :
    singularChains X k →+ TwistedChains X R k :=
  evalChain fun σ ↦ single σ 1

@[simp]
lemma scalarChain_toChain (R : Type) [CommRing R] (σ : SingularSimplex X k) :
    scalarChain R k σ.toChain = single σ 1 :=
  evalChain_toChain _ σ

/-- The boundary of an integral chain with scalars is that of its trivial twist. -/
lemma boundary_scalarChain (c : singularChains X (k + 1)) :
    (EdgeTwist.trivial X R).boundary k (scalarChain R (k + 1) c) =
      scalarChain R k (singularBoundary X k c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := ((EdgeTwist.trivial X R).boundary k).toAddMonoidHom.comp (scalarChain R (k + 1)))
    (g := (scalarChain R k).comp (singularBoundary X k)) fun σ ↦ by
      simp [EdgeTwist.boundary, singularBoundary_toChain, trivial_height, smul_single]) c

lemma scalarChain_mem_within {A : Set X} {c : singularChains X k} (hc : c ∈ chainsWithin A k) :
    scalarChain R k c ∈ twistedWithin R A k :=
  map_mem_of_mem_chainsOf (H := (twistedWithin R A k).toAddSubgroup) (scalarChain R k)
    (fun σ hσ ↦ by rw [scalarChain_toChain]; exact single_mem_supported R 1 hσ) hc

/-- A chain of the trivial twist as an integral singular chain. -/
def ofTwistedInt (k : ℕ) : TwistedChains X ℤ k →+ singularChains X k :=
  liftAddHom fun σ ↦ zmultiplesHom _ σ.toChain

lemma ofTwistedInt_single (σ : SingularSimplex X k) (a : ℤ) :
    ofTwistedInt k (single σ a) = a • σ.toChain := by
  simp [ofTwistedInt]

lemma scalarChain_ofTwistedInt (c : TwistedChains X ℤ k) :
    scalarChain ℤ k (ofTwistedInt k c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a => simp [ofTwistedInt_single, scalarChain, map_zsmul]

/-- The two boundaries agree. -/
lemma singularBoundary_ofTwistedInt (c : TwistedChains X ℤ (k + 1)) :
    singularBoundary X k (ofTwistedInt (k + 1) c) =
      ofTwistedInt k ((EdgeTwist.trivial X ℤ).boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    simp [ofTwistedInt_single, map_zsmul, singularBoundary_toChain, EdgeTwist.boundary,
      trivial_height, map_sum]

/-- A chain lying at one point is a multiple of the constant simplex. -/
lemma eq_smul_const_of_mem_within_singleton {x₀ : X} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R {x₀} k) : ∃ a : R, c = single (ContinuousMap.const _ x₀) a := by
  refine ⟨c (ContinuousMap.const _ x₀), Finsupp.ext fun σ ↦ ?_⟩
  classical
  by_cases h : σ ∈ c.support
  · have : σ = ContinuousMap.const _ x₀ := ContinuousMap.ext fun t ↦ hc h ⟨t, rfl⟩
    subst this; simp
  · rw [Finsupp.notMem_support_iff.1 h]
    rw [Finsupp.single_apply]
    split_ifs with he
    · subst he; exact (Finsupp.notMem_support_iff.1 h).symm
    · rfl

/-- The constant simplices at a point are within it. -/
lemma single_const_mem_within (x₀ : X) (a : R) :
    single (ContinuousMap.const _ x₀ : SingularSimplex X k) a ∈ twistedWithin R {x₀} k :=
  single_mem_supported R a (by rintro _ ⟨t, rfl⟩; rfl)

/-- A chain at a point is a boundary there up to one with the same boundary; so a chain with
boundary at a point becomes a cycle by subtracting a chain at that point. -/
lemma exists_within_singleton_boundary_eq (x₀ : X) {c : TwistedChains X ℤ (k + 1)}
    (hc : (EdgeTwist.trivial X ℤ).boundary k c ∈ twistedWithin ℤ {x₀} k) :
    ∃ e ∈ twistedWithin ℤ {x₀} (k + 1), (EdgeTwist.trivial X ℤ).boundary k e =
      (EdgeTwist.trivial X ℤ).boundary k c := by
  obtain ⟨a, ha⟩ := eq_smul_const_of_mem_within_singleton hc
  have hconst : ∀ n, (EdgeTwist.trivial X ℤ).boundary n
      (single (ContinuousMap.const _ x₀) 1) = (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) •
        single (ContinuousMap.const _ x₀) 1 := fun n ↦ by
    simp [EdgeTwist.boundary, trivial_height, Finset.sum_smul, SingularSimplex.face,
      ContinuousMap.const_comp]
  rcases Nat.even_or_odd k with hk | hk
  · -- the constant of odd degree is a cycle, and so `a = 0`
    refine ⟨0, zero_mem _, ?_⟩
    rcases k with _ | n
    · rw [map_zero, ha]
      have e := congrArg (Finsupp.linearCombination ℤ fun _ : SingularSimplex X 0 ↦ (1 : ℤ)) ha
      rw [EdgeTwist.linearCombination_boundary, linearCombination_single] at e
      have h0 : (EdgeTwist.trivial X ℤ).coboundary 0 (fun _ ↦ (1 : ℤ)) = 0 := funext fun σ ↦ by
        simp [EdgeTwist.coboundary_apply, trivial_height, Fin.sum_univ_two]
      rw [h0] at e
      simp at e
      simp [← e]
    · have e := (EdgeTwist.trivial X ℤ).boundary_boundary c
      rw [ha, ← smul_single_one, map_smul, hconst,
        Fin.sum_neg_one_pow, if_neg (by simpa [parity_simps] using hk)] at e
      simp at e
      simp [ha, e]
  · refine ⟨single (ContinuousMap.const _ x₀) a, single_const_mem_within x₀ a, ?_⟩
    rw [← smul_single_one, map_smul, hconst, Fin.sum_neg_one_pow,
      if_neg (by simpa [parity_simps] using hk), one_smul, smul_single_one, ha]

/-- A path connected space with vanishing integral homology in positive degrees is acyclic modulo
a point, over every commutative ring. -/
theorem isPointAcyclic_of_subsingleton_singularHomology [PathConnectedSpace X]
    (h : ∀ n, 0 < n → Subsingleton (singularHomology n X)) (x₀ : X) : IsPointAcyclic R x₀ := by
  have hZ : IsPointAcyclic ℤ x₀ := by
    refine ⟨fun c _ ↦ ?_, fun n c _ hc ↦ ?_⟩
    · let P : X → TwistedChains X ℤ 1 := fun x ↦
        scalarChain ℤ 1 (pathSimplex (PathConnectedSpace.somePath x₀ x).toContinuousMap).toChain
      let w : TwistedChains X ℤ 0 →ₗ[ℤ] TwistedChains X ℤ 1 :=
        linearCombination ℤ fun σ : SingularSimplex X 0 ↦ P (σ (simplexVertex 0))
      refine ⟨w c, by rw [twistedWithin_univ]; exact Submodule.mem_top, ?_⟩
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem (hx (by rw [twistedWithin_univ]; exact Submodule.mem_top))
          (hy (by rw [twistedWithin_univ]; exact Submodule.mem_top))
      | single σ a =>
        have hσ := eq_const_vertex σ
        have e : (EdgeTwist.trivial X ℤ).boundary 0 (P (σ (simplexVertex 0))) =
            single σ 1 - single (ContinuousMap.const _ x₀) 1 := by
          simp only [P, boundary_scalarChain, singularBoundary_pathSimplex, map_sub]
          rw [show (PathConnectedSpace.somePath x₀ (σ (simplexVertex 0))).toContinuousMap 0 = x₀
            from Path.source _, show (PathConnectedSpace.somePath x₀
              (σ (simplexVertex 0))).toContinuousMap 1 = σ (simplexVertex 0) from Path.target _,
            ← hσ]
          simp [scalarChain]
        rw [← smul_single_one σ a, map_smul, map_smul, linearCombination_single, one_smul, e,
          ← smul_sub, sub_sub_cancel]
        exact Submodule.smul_mem _ _ (single_const_mem_within x₀ 1)
    · obtain ⟨e, he, hec⟩ := exists_within_singleton_boundary_eq x₀ hc
      have hcyc : ofTwistedInt (n + 1) (c - e) ∈ singularCycles X n := by
        rw [singularCycles, AddMonoidHom.mem_ker, singularBoundary_ofTwistedInt, map_sub, hec,
          sub_self, map_zero]
      have := h (n + 1) n.succ_pos
      obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ⟨_, hcyc⟩).1 (Subsingleton.elim _ _)
      refine ⟨scalarChain ℤ (n + 2) w, by rw [twistedWithin_univ]; exact Submodule.mem_top, ?_⟩
      rw [boundary_scalarChain, hw, scalarChain_ofTwistedInt, sub_sub_cancel]
      exact he
  have hb : ∀ (n : ℕ) (c : TwistedChains X ℤ (n + 1)),
      mapCoeffs (Int.castRingHom R) n ((EdgeTwist.trivial X ℤ).boundary n c) =
        (EdgeTwist.trivial X R).boundary n (mapCoeffs (Int.castRingHom R) (n + 1) c) :=
    fun n c ↦ by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a =>
      simp [mapCoeffs_single, EdgeTwist.boundary, trivial_height, map_sum,
        Finset.smul_sum]
  have lift : ∀ {n m : ℕ} (f : TwistedChains X ℤ n →ₗ[ℤ] TwistedChains X ℤ m),
      ∃ g : TwistedChains X R n →ₗ[R] TwistedChains X R m, ∀ c,
        g (mapCoeffs (Int.castRingHom R) n c) = mapCoeffs (Int.castRingHom R) m (f c) := fun f ↦ by
    refine ⟨linearCombination R fun σ ↦ mapCoeffs (Int.castRingHom R) _ (f (single σ 1)),
      fun c ↦ ?_⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a =>
      rw [mapCoeffs_single, linearCombination_single, ← smul_single_one σ a, map_smul,
        map_smulₛₗ]
  refine ⟨fun c _ ↦ ?_, fun n c _ hc ↦ ?_⟩
  · obtain ⟨f, -, hf⟩ := hZ.exists_contraction_zero
    obtain ⟨g, hg⟩ := lift f
    refine ⟨g c, by rw [twistedWithin_univ]; exact Submodule.mem_top,
      EdgeTwist.forall_mem_within (LinearMap.id - (EdgeTwist.trivial X R).boundary 0 ∘ₗ g)
        (fun σ hσ ↦ ?_) (A := univ) (by rw [twistedWithin_univ]; exact Submodule.mem_top)⟩
    have := mapCoeffs_mem_within (Int.castRingHom R) (hf σ (subset_univ _))
    rw [map_sub, hb, ← hg, mapCoeffs_single, map_one] at this
    exact this
  · obtain ⟨f, hfh⟩ := hZ.exists_contraction n
    obtain ⟨f', -, hf'⟩ := hZ.exists_contraction_succ hfh
    obtain ⟨g, hg⟩ := lift f
    obtain ⟨g', hg'⟩ := lift f'
    have hgS : ∀ e ∈ twistedWithin R {x₀} n, g e = 0 := fun e he ↦ by
      obtain ⟨a, rfl⟩ := eq_smul_const_of_mem_within_singleton he
      rw [← smul_single_one, map_smul, show single (ContinuousMap.const _ x₀) (1 : R) =
        mapCoeffs (Int.castRingHom R) n (single (ContinuousMap.const _ x₀) 1) by
          rw [mapCoeffs_single, map_one], hg, hfh.2.1 _ (single_const_mem_within x₀ 1), map_zero,
        smul_zero]
    refine ⟨g' c, by rw [twistedWithin_univ]; exact Submodule.mem_top, ?_⟩
    have key := EdgeTwist.forall_mem_within (LinearMap.id -
      g ∘ₗ (EdgeTwist.trivial X R).boundary n - (EdgeTwist.trivial X R).boundary (n + 1) ∘ₗ g')
      (A := univ) (N := twistedWithin R {x₀} (n + 1)) (fun σ hσ ↦ ?_)
      (c := c) (by rw [twistedWithin_univ]; exact Submodule.mem_top)
    · simpa [hgS _ hc] using key
    · have := mapCoeffs_mem_within (Int.castRingHom R) (hf' σ (subset_univ _))
      rw [map_sub, map_sub, hb, ← hg, ← hg', hb, mapCoeffs_single, map_one] at this
      exact this

/-- A contractible space is acyclic modulo a point. -/
theorem isPointAcyclic_of_contractible [ContractibleSpace X] (x₀ : X) : IsPointAcyclic R x₀ := by
  refine isPointAcyclic_of_subsingleton_singularHomology (fun n hn ↦ ?_) x₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := subsingleton_reducedHomology_of_contractible (X := X) (n := m + 1)
  exact (reducedHomologyEquiv X m).symm.injective.subsingleton

/-- A convex piece is contractible. -/
lemma IsConvexPiece.contractibleSpace {A : Set X} (hA : IsConvexPiece A) (hne : A.Nonempty) :
    ContractibleSpace A := by
  obtain ⟨n, C, hC, ⟨e⟩⟩ := hA
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, (e ⟨hne.choose, hne.choose_spec⟩).2⟩
  exact e.toHomotopyEquiv.contractibleSpace

/-- A subspace acyclic modulo a point gives an acyclic pair of sets in the ambient space. -/
lemma isRelAcyclic_singleton_of_isPointAcyclic {A : Set X} {z : A} (h : IsPointAcyclic R z) :
    (EdgeTwist.trivial X R).IsRelAcyclic A {(z : X)} := by
  have hpush : ∀ {n : ℕ} {e : TwistedChains A R n},
      e ∈ twistedWithin R {z} n → pushTwisted R (subtypeInclusion A) n e ∈
        twistedWithin R {(z : X)} n := fun {n e} he ↦
    pushTwisted_mem_within _ (by rintro _ rfl; rfl) he
  have hin : ∀ {n : ℕ} (e : TwistedChains A R n),
      pushTwisted R (subtypeInclusion A) n e ∈ twistedWithin R A n := fun {n} e ↦
    pushTwisted_mem_within _ (A := univ) (fun y _ ↦ y.2) (by rw [twistedWithin_univ]; trivial)
  refine ⟨fun c hc ↦ ?_, fun n c hc hdc ↦ ?_⟩
  · obtain ⟨c', rfl⟩ := exists_pushTwisted_eq hc
    obtain ⟨w, -, hw⟩ := h.zero c' (by rw [twistedWithin_univ]; trivial)
    refine ⟨_, hin w, ?_⟩
    rw [← EdgeTwist.boundary_pushTwisted, ← map_sub]
    exact hpush hw
  · obtain ⟨c', rfl⟩ := exists_pushTwisted_eq hc
    rw [← EdgeTwist.boundary_pushTwisted] at hdc
    obtain ⟨a, ha⟩ := eq_smul_const_of_mem_within_singleton hdc
    have hd' : (EdgeTwist.trivial A R).boundary n c' = single (ContinuousMap.const _ z) a :=
      pushTwisted_subtype_injective A <| by
        rw [show (EdgeTwist.trivial A R) = (EdgeTwist.trivial X R).comap (subtypeInclusion A)
          from rfl, ha, pushTwisted_single]
        rfl
    obtain ⟨w, -, hw⟩ := h.succ n c' (by rw [twistedWithin_univ]; trivial)
      (hd' ▸ single_const_mem_within z a)
    refine ⟨_, hin w, ?_⟩
    rw [← EdgeTwist.boundary_pushTwisted, ← map_sub]
    exact hpush hw

/-- Two nested sets, each acyclic modulo a common point, form an acyclic pair. -/
theorem isRelAcyclic_of_singleton {θ : EdgeTwist X R} {A B : Set X} {z : X} (hBA : B ⊆ A)
    (hz : z ∈ B) (hA : θ.IsRelAcyclic A {z}) (hB : θ.IsRelAcyclic B {z}) :
    θ.IsRelAcyclic A B := by
  have hzB : ∀ n, twistedWithin R {z} n ≤ twistedWithin R B n := fun n ↦
    twistedWithin_mono (singleton_subset_iff.2 hz)
  refine ⟨fun c hc ↦ ?_, fun n c hc hdc ↦ ?_⟩
  · obtain ⟨w, hw, h⟩ := hA.zero c hc
    exact ⟨w, hw, hzB _ h⟩
  · obtain ⟨w', hw'B, hw'⟩ : ∃ w' ∈ twistedWithin R B (n + 1),
        θ.boundary n c - θ.boundary n w' ∈ twistedWithin R {z} n := by
      cases n with
      | zero => exact hB.zero _ hdc
      | succ n => exact hB.succ n _ hdc (by rw [θ.boundary_boundary]; exact zero_mem _)
    obtain ⟨w, hw, h⟩ := hA.succ n (c - w') (sub_mem hc (twistedWithin_mono hBA hw'B))
      (by rwa [map_sub])
    refine ⟨w, hw, ?_⟩
    have := add_mem (hzB _ h) hw'B
    rwa [sub_right_comm, sub_add_cancel] at this

/-- A pair `(V, D)` is acyclic when `(V, V ∩ D)` is. -/
lemma isRelAcyclic_of_inter {θ : EdgeTwist X R} {V D : Set X}
    (h : θ.IsRelAcyclic V (V ∩ D)) : θ.IsRelAcyclic V D := by
  refine ⟨fun c hc ↦ ?_, fun n c hc hdc ↦ ?_⟩
  · obtain ⟨w, hw, h'⟩ := h.zero c hc
    exact ⟨w, hw, twistedWithin_mono inter_subset_right h'⟩
  · obtain ⟨w, hw, h'⟩ := h.succ n c hc
      (by rw [twistedWithin_inter]; exact ⟨θ.boundary_mem_within hc, hdc⟩)
    exact ⟨w, hw, twistedWithin_mono inter_subset_right h'⟩

/-- A set with flat boxes has arbitrarily small acyclic pairs. -/
theorem hasAcyclicPairs_of_hasFlatBoxes {D : Set X} (hD : HasFlatBoxes D) :
    HasAcyclicPairs R D := fun x hx U hU ↦ by
  obtain ⟨V, hVU, hxV, hVbox⟩ := hD x hx U hU
  obtain ⟨hV, n, J, a, b, e, -, hJ, hJa, hJb, hD'⟩ := id hVbox
  refine ⟨V, hV.mem_nhds hxV, hVU, isRelAcyclic_of_inter ?_⟩
  have hne : (V ∩ D).Nonempty := ⟨x, hxV, hx⟩
  have hconv : IsConvexPiece (V ∩ D) := by
    let C : Set (Fin n → ℝ) := {z | z ∈ Set.univ.pi J ∧ z a = 0 ∧ z b = 0}
    refine ⟨n, C, ?_, ⟨{
      toFun := fun y ↦ ⟨(e ⟨y.1, y.2.1⟩ : Fin n → ℝ), (e ⟨y.1, y.2.1⟩).2, (hD' _).1 y.2.2⟩
      invFun := fun z ↦ ⟨(e.symm ⟨z.1, z.2.1⟩ : V), (e.symm ⟨z.1, z.2.1⟩).2,
        (hD' _).2 (by simpa using z.2.2)⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩⟩
    exact (convex_pi fun i _ ↦ hJ i).inter
      ((convex_hyperplane (IsLinearMap.mk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) :
        IsLinearMap ℝ fun z : Fin n → ℝ ↦ z a) 0).inter
      (convex_hyperplane (IsLinearMap.mk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) :
        IsLinearMap ℝ fun z : Fin n → ℝ ↦ z b) 0))
  have : ContractibleSpace V := hVbox.isConvexPiece.contractibleSpace ⟨x, hxV⟩
  have : ContractibleSpace ↥(V ∩ D) := hconv.contractibleSpace hne
  exact isRelAcyclic_of_singleton inter_subset_left ⟨hxV, hx⟩
    (isRelAcyclic_singleton_of_isPointAcyclic (z := (⟨x, hxV⟩ : V))
      (isPointAcyclic_of_contractible _))
    (isRelAcyclic_singleton_of_isPointAcyclic (z := (⟨x, hxV, hx⟩ : ↥(V ∩ D)))
      (isPointAcyclic_of_contractible _))

end Canon
