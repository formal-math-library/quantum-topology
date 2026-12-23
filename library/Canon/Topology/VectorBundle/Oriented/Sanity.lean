/-
Tests for orientations of real vector bundles.
-/
import Canon.Topology.VectorBundle.Oriented
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for `Bundle.VectorBundleOrientation`

* An orientation is determined by the orientations of the fibres (`ext`); the local
  trivialization that it provides near a point is defined on a neighbourhood of the point
  (`baseSet_mem_nhds`); in positive rank its opposite is another orientation (`neg`, `neg_ne`);
  over the empty base there is exactly one (`existsUnique_of_isEmpty`).
* Examples: every ordered basis of `F` gives an orientation of the trivial bundle `B × F`
  (`trivialOrientation`, `trivialOrientation_orientation`, `nonempty_trivial_real`); over a
  connected base with a point the trivial line bundle has exactly two orientations
  (`isLocallyConstant_orientation`, `orientation_eq_of_preconnectedSpace`,
  `eq_trivial_or_eq_neg_trivial`, `orientation_eq_real`).
* Rank zero: every fibre has the orientation of the empty basis, so there is one orientation
  (`rankZero_orientation_eq`, `existsUnique_rankZero`, `not_exists_rankZero_neg`).
* Something that fails: the orientations of the fibres of the trivial line bundle over the real
  line that change at `0` do not form an orientation (`not_exists_orientation_eq_ite`).
* The condition is local: over a discrete base the fibres are oriented independently
  (`ofDiscrete`, `ofDiscrete_orientation`).
* For the fibre `ℝⁿ`, in every rank, the condition is the one stated with the orientation of the
  standard basis of `ℝⁿ` (`exists_trivialization_standard`, `ofStandard`): a trivialization that
  reaches another basis is followed by the automorphism that moves it to the standard one
  (`exists_trivialization_map`).
-/

namespace Bundle.VectorBundleOrientationSanity

open Bundle Set Module

section General

variable {B : Type*} {F : Type*} {E : B → Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- An orientation of a real vector bundle is determined by the orientations of the fibres. -/
theorem ext {ω ω' : VectorBundleOrientation F E} (h : ∀ b, ω.orientation b = ω'.orientation b) :
    ω = ω' := by
  cases ω
  cases ω'
  congr
  exact funext h

/-- The local trivialization that an orientation provides near a point is defined on a
neighbourhood of that point. -/
theorem baseSet_mem_nhds (ω : VectorBundleOrientation F E) (b₀ : B) :
    (ω.exists_trivialization b₀).choose.baseSet ∈ nhds b₀ :=
  (ω.exists_trivialization b₀).choose.open_baseSet.mem_nhds
    (ω.exists_trivialization b₀).choose_spec.choose_spec.1

/-- The opposite of an orientation of a real vector bundle of positive rank: every fibre gets
the opposite orientation. -/
noncomputable def neg (hF : 0 < finrank ℝ F) (ω : VectorBundleOrientation F E) :
    VectorBundleOrientation F E where
  orientation b := -ω.orientation b
  exists_trivialization b₀ := by
    obtain ⟨e, he, hb₀, β, ho⟩ := ω.exists_trivialization b₀
    exact ⟨e, he, hb₀, β.unitsSMul (Function.update 1 ⟨0, hF⟩ (-1)), fun b hb =>
      (Module.Ray.map_neg _ _).trans
        ((congrArg _ (ho b hb)).trans (Basis.orientation_neg_single β ⟨0, hF⟩).symm)⟩

/-- The opposite orientation is another orientation, as soon as the base has a point. -/
theorem neg_ne [Nonempty B] (hF : 0 < finrank ℝ F) (ω : VectorBundleOrientation F E) :
    neg hF ω ≠ ω := fun h =>
  (Module.Ray.ne_neg_self (ω.orientation (Classical.arbitrary B))).symm
    (congrArg (fun ω' : VectorBundleOrientation F E => ω'.orientation (Classical.arbitrary B)) h)

/-- Over the empty base there is exactly one orientation. -/
theorem existsUnique_of_isEmpty [IsEmpty B] : ∃! _ : VectorBundleOrientation F E, True :=
  ⟨⟨fun b => isEmptyElim b, fun b => isEmptyElim b⟩, trivial,
    fun _ _ => ext fun b => isEmptyElim b⟩

end General

section Trivial

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The trivial bundle `B × F` is orientable: every ordered basis of `F` gives the orientation of
the trivial bundle that takes the orientation of this basis in every fibre. -/
noncomputable def trivialOrientation (β : Basis (Fin (finrank ℝ F)) ℝ F) :
    VectorBundleOrientation F (Bundle.Trivial B F) where
  orientation _ := β.orientation
  exists_trivialization b₀ := by
    refine ⟨Bundle.Trivial.trivialization B F, inferInstance, mem_univ b₀, β, fun b hb => ?_⟩
    have h : (Bundle.Trivial.trivialization B F).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ F :=
      LinearEquiv.ext fun _ => rfl
    rw [h, Orientation.map_refl, Equiv.refl_apply]

/-- The orientation of the trivial bundle given by a basis of `F` takes the orientation of this
basis in every fibre. -/
theorem trivialOrientation_orientation (β : Basis (Fin (finrank ℝ F)) ℝ F) (b : B) :
    (trivialOrientation B F β).orientation b = β.orientation :=
  rfl

end Trivial

section Line

variable {B : Type*} [TopologicalSpace B]

/-- On a trivial line bundle the fibre orientations of an orientation are locally constant. -/
theorem isLocallyConstant_orientation (ω : VectorBundleOrientation ℝ (Bundle.Trivial B ℝ)) :
    IsLocallyConstant (Y := Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) fun b => ω.orientation b := by
  rw [IsLocallyConstant.iff_exists_open]
  intro b₀
  obtain ⟨e, he, hb₀, β, hβ⟩ := ω.exists_trivialization b₀
  obtain ⟨o, ho⟩ : ∃ o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)), ∀ b (hb : b ∈ e.baseSet),
      Orientation.map _ (e.linearEquivAt ℝ b hb) (ω.orientation b) = o := ⟨β.orientation, hβ⟩
  let c : B → ℝ := fun b => (e (⟨b, 1⟩ : TotalSpace ℝ (Bundle.Trivial B ℝ))).2
  have hc : ContinuousOn c e.baseSet := by
    have h1 : Continuous (fun b : B => (⟨b, 1⟩ : TotalSpace ℝ (Bundle.Trivial B ℝ))) :=
      (Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp
        (Continuous.prodMk continuous_id continuous_const)
    exact continuous_snd.comp_continuousOn
      (e.continuousOn.comp h1.continuousOn fun b hb => e.mem_source.2 hb)
  have hcL : ∀ b (hb : b ∈ e.baseSet), e.linearEquivAt ℝ b hb (1 : ℝ) = c b := fun b hb =>
    e.linearEquivAt_apply (R := ℝ) b hb 1
  have hc0 : c b₀ ≠ 0 := by
    rw [← hcL b₀ hb₀]
    exact (e.linearEquivAt ℝ b₀ hb₀).map_ne_zero_iff.2 one_ne_zero
  refine ⟨e.baseSet ∩ c ⁻¹' {x | 0 < (c b₀)⁻¹ * x},
    hc.isOpen_inter_preimage e.open_baseSet
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)),
    ⟨hb₀, by simp [hc0]⟩, ?_⟩
  rintro b ⟨hb, hpos⟩
  apply (Orientation.map _ (e.linearEquivAt ℝ b hb)).injective
  rw [ho b hb]
  have h0 : ω.orientation b₀ = Orientation.map _ (e.linearEquivAt ℝ b₀ hb₀).symm o := by
    rw [← ho b₀ hb₀, ← Orientation.map_symm, Equiv.symm_apply_apply]
  have hcomp : Orientation.map _ (e.linearEquivAt ℝ b hb) (ω.orientation b₀) =
      Orientation.map _ ((e.linearEquivAt ℝ b₀ hb₀).symm.trans (e.linearEquivAt ℝ b hb)) o := by
    rw [h0]
    generalize o = x
    induction x using Module.Ray.ind with | h v hv => rfl
  rw [hcomp]
  symm
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp), LinearMap.det_ring]
  have hs : (e.linearEquivAt ℝ b₀ hb₀).symm (1 : ℝ) = (c b₀)⁻¹ • (1 : ℝ) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hcL b₀ hb₀, smul_eq_mul, inv_mul_cancel₀ hc0]
  change 0 < e.linearEquivAt ℝ b hb ((e.linearEquivAt ℝ b₀ hb₀).symm 1)
  rw [hs, map_smul, hcL b hb]
  exact hpos

/-- On the trivial line bundle over a connected base an orientation takes the same orientation of
`ℝ` in all fibres. -/
theorem orientation_eq_of_preconnectedSpace [PreconnectedSpace B]
    (ω : VectorBundleOrientation ℝ (Bundle.Trivial B ℝ)) (a b : B) :
    (ω.orientation a : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) = ω.orientation b :=
  (isLocallyConstant_orientation ω).apply_eq_of_preconnectedSpace a b

/-- The trivial line bundle over a connected base with a point has exactly two orientations:
that of a basis of `ℝ` in every fibre, and the opposite one. -/
theorem eq_trivial_or_eq_neg_trivial [PreconnectedSpace B] [Nonempty B]
    (ω : VectorBundleOrientation ℝ (Bundle.Trivial B ℝ))
    (β : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) :
    ω = trivialOrientation B ℝ β ∨ ω = neg (by simp) (trivialOrientation B ℝ β) := by
  rcases Orientation.eq_or_eq_neg (ω.orientation (Classical.arbitrary B)) β.orientation (by simp)
    with h | h
  · exact Or.inl (ext fun b =>
      (orientation_eq_of_preconnectedSpace ω b (Classical.arbitrary B)).trans h)
  · exact Or.inr (ext fun b =>
      (orientation_eq_of_preconnectedSpace ω b (Classical.arbitrary B)).trans h)

/-- On the trivial line bundle over the real line an orientation takes the same orientation of
`ℝ` in all fibres. -/
theorem orientation_eq_real (ω : VectorBundleOrientation ℝ (Bundle.Trivial ℝ ℝ)) (a b : ℝ) :
    (ω.orientation a : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) = ω.orientation b :=
  orientation_eq_of_preconnectedSpace ω a b

/-- A choice of fibre orientations that is not an orientation: on the trivial line bundle over
the real line, taking an orientation of `ℝ` in the fibres over the negative numbers and the
opposite one in the others. -/
theorem not_exists_orientation_eq_ite (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ ∃ ω : VectorBundleOrientation ℝ (Bundle.Trivial ℝ ℝ),
      ∀ b : ℝ, ω.orientation b = if b < 0 then o else -o := by
  rintro ⟨ω, hω⟩
  have h := orientation_eq_real ω (-1) 1
  rw [hω, hω, if_pos (by norm_num), if_neg (by norm_num)] at h
  exact Module.Ray.ne_neg_self o h

/-- The trivial line bundle over the real line is orientable. -/
theorem nonempty_trivial_real : Nonempty (VectorBundleOrientation ℝ (Bundle.Trivial ℝ ℝ)) :=
  ⟨trivialOrientation ℝ ℝ (Module.finBasis ℝ ℝ)⟩

end Line

section RankZero

variable {B : Type*} [TopologicalSpace B]

/-- In rank zero an orientation takes, in every fibre of a trivial bundle, the orientation of the
empty basis. -/
theorem rankZero_orientation_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : finrank ℝ F = 0) (ω : VectorBundleOrientation F (Bundle.Trivial B F))
    (β : Basis (Fin (finrank ℝ F)) ℝ F) (b : B) :
    (ω.orientation b : Orientation ℝ F (Fin (finrank ℝ F))) = β.orientation := by
  have : IsEmpty (Fin (finrank ℝ F)) := by rw [hF]; infer_instance
  obtain ⟨e, he, hb, γ, hγ⟩ := ω.exists_trivialization b
  apply (Orientation.map _ (e.linearEquivAt ℝ b hb)).injective
  rw [hγ b hb, γ.orientation_isEmpty, β.orientation_isEmpty, Orientation.map_positiveOrientation_of_isEmpty]

/-- A trivial bundle of rank zero has exactly one orientation, whatever the base. -/
theorem existsUnique_rankZero :
    ∃! _ : VectorBundleOrientation (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))), True :=
  ⟨trivialOrientation B _ (Module.finBasis ℝ _), trivial, fun ω _ => ext fun b =>
    (rankZero_orientation_eq finrank_euclideanSpace_fin ω (Module.finBasis ℝ _) b).trans
      (trivialOrientation_orientation B _ (Module.finBasis ℝ _) b).symm⟩

/-- Over a point, the negative orientation of the zero space is not an orientation of the bundle
of rank zero. -/
theorem not_exists_rankZero_neg
    (β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ ∃ ω : VectorBundleOrientation (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 0))),
      ω.orientation PUnit.unit = -β.orientation := by
  rintro ⟨ω, hω⟩
  rw [rankZero_orientation_eq finrank_euclideanSpace_fin ω β] at hω
  exact Module.Ray.ne_neg_self _ hω

end RankZero

section Discrete

variable {B : Type*} [TopologicalSpace B] [DiscreteTopology B] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The condition on an orientation is local: over a discrete base every choice of ordered bases
of the fibres of the trivial bundle gives an orientation, and the orientations over different
points need not agree. -/
noncomputable def ofDiscrete (s : B → Basis (Fin (finrank ℝ F)) ℝ F) :
    VectorBundleOrientation F (Bundle.Trivial B F) where
  orientation b := (s b).orientation
  exists_trivialization b₀ := by
    have he : ((Bundle.Trivial.trivialization B F).restrOpen {b₀} (isOpen_discrete _)).IsLinear ℝ :=
      ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    refine ⟨(Bundle.Trivial.trivialization B F).restrOpen {b₀} (isOpen_discrete _), he,
      ⟨mem_univ b₀, rfl⟩, s b₀, fun b hb => ?_⟩
    obtain rfl : b = b₀ := hb.2
    have h : ((Bundle.Trivial.trivialization B F).restrOpen {b} (isOpen_discrete _)).linearEquivAt
        ℝ b hb = LinearEquiv.refl ℝ F :=
      LinearEquiv.ext fun _ => rfl
    rw [h, Orientation.map_refl, Equiv.refl_apply]

/-- The orientation of the trivial bundle over a discrete base given by a choice of bases of the
fibres takes their orientations. -/
theorem ofDiscrete_orientation (s : B → Basis (Fin (finrank ℝ F)) ℝ F) (b : B) :
    (ofDiscrete s).orientation b = (s b).orientation :=
  rfl

end Discrete

section Standard

/-- A linear local trivialization may be followed by a linear automorphism of the model fibre:
the result is a linear local trivialization over the same open set, and it carries an orientation
of a fibre to the image under the automorphism of the orientation that the first one gives. -/
theorem exists_trivialization_map {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (f : F ≃ₗ[ℝ] F) :
    ∃ (e' : Trivialization F (π F E)) (_ : e'.IsLinear ℝ), e'.baseSet = e.baseSet ∧
      ∀ b (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
        (x : Orientation ℝ (E b) (Fin (finrank ℝ F))),
        Orientation.map _ (e'.linearEquivAt ℝ b hb') x =
          Orientation.map _ f (Orientation.map _ (e.linearEquivAt ℝ b hb) x) := by
  have he' : (e.transFiberHomeomorph f.toContinuousLinearEquiv.toHomeomorph).IsLinear ℝ :=
    ⟨fun b hb => ⟨fun x y => (congrArg f ((e.linear ℝ hb).map_add x y)).trans (map_add f _ _),
      fun c x => (congrArg f ((e.linear ℝ hb).map_smul c x)).trans (map_smul f _ _)⟩⟩
  refine ⟨e.transFiberHomeomorph f.toContinuousLinearEquiv.toHomeomorph, he', rfl,
    fun b hb hb' x => ?_⟩
  have hL : (e.transFiberHomeomorph f.toContinuousLinearEquiv.toHomeomorph).linearEquivAt ℝ b hb' =
      (e.linearEquivAt ℝ b hb).trans f :=
    LinearEquiv.ext fun _ => rfl
  rw [hL]
  induction x using Module.Ray.ind with | h w hw => rfl

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- For a bundle with fibre `ℝⁿ`, an orientation is carried, near each point, by some linear
local trivialization to the orientation of the standard basis of `ℝⁿ` in all fibres: follow the
given trivialization by the automorphism that sends its basis to the standard one. -/
theorem exists_trivialization_standard
    (ω : VectorBundleOrientation (EuclideanSpace ℝ (Fin n)) E) (b₀ : B) :
    ∃ (e : Trivialization (EuclideanSpace ℝ (Fin n)) (π (EuclideanSpace ℝ (Fin n)) E))
      (_ : e.IsLinear ℝ), b₀ ∈ e.baseSet ∧
        ∀ b (hb : b ∈ e.baseSet), Orientation.map _ (e.linearEquivAt ℝ b hb) (ω.orientation b) =
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
  obtain ⟨e, he, hb₀, β, ho⟩ := ω.exists_trivialization b₀
  obtain ⟨e', he', hbase, h⟩ := exists_trivialization_map e
    (β.equiv ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)) (Equiv.refl _))
  refine ⟨e', he', hbase ▸ hb₀, fun b hb => ?_⟩
  rw [h b (hbase ▸ hb) hb, ho, ← Basis.orientation_map, Basis.map_equiv]
  simp

/-- For a bundle with fibre `ℝⁿ`, a choice of orientations of the fibres that some linear local
trivialization carries, near each point, to the orientation of the standard basis of `ℝⁿ` is an
orientation. -/
noncomputable def ofStandard
    (s : ∀ b, Orientation ℝ (E b) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (h : ∀ b₀, ∃ (e : Trivialization (EuclideanSpace ℝ (Fin n))
        (π (EuclideanSpace ℝ (Fin n)) E)) (_ : e.IsLinear ℝ), b₀ ∈ e.baseSet ∧
          ∀ b (hb : b ∈ e.baseSet), Orientation.map _ (e.linearEquivAt ℝ b hb) (s b) =
            ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
              (finCongr finrank_euclideanSpace_fin.symm)).orientation) :
    VectorBundleOrientation (EuclideanSpace ℝ (Fin n)) E where
  orientation := s
  exists_trivialization b₀ :=
    let ⟨e, he, hb₀, he'⟩ := h b₀
    ⟨e, he, hb₀, _, he'⟩

end Standard

end Bundle.VectorBundleOrientationSanity
