/-
Tests for atlases of principal bundles and for associated vector bundles.
-/
import Canon.Lemmas.Topology.OrthonormalFrameRotate
import Canon.Published3.Topology.AssociatedVectorBundle
import Canon.Topology.FiberBundle.BorelConstruction.Sanity
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Topology.OrthonormalFrameBundle.Rotate.Sanity

/-!
# The vector bundle associated to a principal bundle, tested

* The equivariant charts of a principal bundle with a right action are an atlas, and every atlas
  comes from one right action.
* The coordinates of a point in two charts differ by the transition function.
* The total space of the associated vector bundle is the Borel construction.
* The frame of a point has the columns of a matrix as coordinates in every chart, depends
  continuously on the point, and turns the right action on the principal bundle into the right
  action on frames.  For the group `O(n)` itself every orthonormal frame comes from exactly one
  point.
* The Möbius band is the vector bundle associated to the real line over the circle.
-/

namespace Published3.PrincipalAtlasSanity

open Bundle MulOpposite PrincipalAtlas
open PrincipalBundle.BorelConstruction (mk)

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] {P B : Type*} [TopologicalSpace P]
  [TopologicalSpace B] {proj : P → B} {ι : Type*} {n : ℕ}

/-- Charts of a principal bundle that turn the right action into right multiplication are an atlas,
if their domains cover the base. -/
theorem exists_atlas (Q : PrincipalBundle.{u} G B) (e : ι → Trivialization G Q.proj)
    (he : ∀ i, ∀ p ∈ (e i).source, ∀ g : G, (e i (op g • p)).2 = (e i p).2 * g)
    (hcov : ∀ b, ∃ i, b ∈ (e i).baseSet) : ∃ A : PrincipalAtlas G Q.proj ι, A.chart = e := by
  choose k hk using hcov
  refine ⟨⟨e, k, hk, fun {i j b} hi hj g => ?_⟩, rfl⟩
  have h : Q.proj ((e i).toOpenPartialHomeomorph.symm (b, 1)) = b := (e i).proj_symm_apply' hi
  rw [Trivialization.coordChange, Q.symm_mk_eq_smul (he i) hi,
    he j _ ((e j).mem_source.2 (by rwa [h])), Trivialization.coordChange]

/-- Every principal bundle has an atlas of such charts. -/
theorem exists_atlas_base (Q : PrincipalBundle.{u} G B) :
    ∃ A : PrincipalAtlas G Q.proj B, ∀ i, ∀ p ∈ (A.chart i).source, ∀ g : G,
      (A.chart i (op g • p)).2 = (A.chart i p).2 * g := by
  choose e hb he using Q.exists_trivialization
  obtain ⟨A, rfl⟩ := exists_atlas Q e he fun b => ⟨b, hb b⟩
  exact ⟨A, he⟩

/-- The coordinates of a point in two charts differ by the transition function on the left. -/
theorem snd_eq_transition_mul (A : PrincipalAtlas G proj ι) {i j : ι} {p : P}
    (hi : proj p ∈ (A.chart i).baseSet) (hj : proj p ∈ (A.chart j).baseSet) :
    (A.chart j p).2 = A.transition i j (proj p) * (A.chart i p).2 := by
  rw [transition, ← A.coordChange_eq_mul hi hj,
    Trivialization.coordChange_apply_snd _ _ hi]

/-- An atlas comes from a right action of `G` on the total space, for which the projection is a
principal bundle: the action which is right multiplication in every chart. -/
theorem exists_mulAction (A : PrincipalAtlas G proj ι) :
    ∃ _ : MulAction Gᵐᵒᵖ P, IsRightPrincipalBundle G proj ∧
      ∀ (i : ι) (p : P) (g : G), proj p ∈ (A.chart i).baseSet →
        (A.chart i (op g • p)).2 = (A.chart i p).2 * g := by
  let k (p : P) : ι := A.indexAt (proj p)
  have hk (p : P) : proj p ∈ (A.chart (k p)).baseSet := A.mem_baseSet_at (proj p)
  let act (g : G) (p : P) : P :=
    (A.chart (k p)).toOpenPartialHomeomorph.symm (proj p, (A.chart (k p) p).2 * g)
  have hproj (g : G) (p : P) : proj (act g p) = proj p := (A.chart (k p)).proj_symm_apply' (hk p)
  have hact (i : ι) (g : G) (p : P) (hi : proj p ∈ (A.chart i).baseSet) :
      (A.chart i (act g p)).2 = (A.chart i p).2 * g := by
    rw [snd_eq_transition_mul A (hk p) hi, mul_assoc, transition,
      ← A.coordChange_eq_mul (hk p) hi, Trivialization.coordChange]
  have hext {p q : P} (h : proj p = proj q) (h' : (A.chart (k q) p).2 = (A.chart (k q) q).2) :
      p = q := by
    have hp : p ∈ (A.chart (k q)).source := (A.chart (k q)).mem_source.2 (h ▸ hk q)
    have hq : q ∈ (A.chart (k q)).source := (A.chart (k q)).mem_source.2 (hk q)
    exact (A.chart (k q)).injOn hp hq (Prod.ext (((A.chart (k q)).coe_fst hp).trans
      (h.trans ((A.chart (k q)).coe_fst hq).symm)) h')
  let m : MulAction Gᵐᵒᵖ P :=
    { smul := fun g p => act g.unop p
      one_smul := fun p => hext (hproj _ p) (by
        change (A.chart (k p) (act 1 p)).2 = _
        rw [hact _ _ _ (hk p), mul_one])
      mul_smul := fun g h p => by
        change act (h.unop * g.unop) p = act g.unop (act h.unop p)
        refine hext (by rw [hproj, hproj, hproj]) ?_
        have h1 : proj p ∈ (A.chart (k (act g.unop (act h.unop p)))).baseSet := by
          have := hk (act g.unop (act h.unop p))
          rwa [hproj, hproj] at this
        rw [hact _ _ _ h1, hact _ _ _ (by rwa [hproj]), hact _ _ _ h1, mul_assoc] }
  refine ⟨m, fun b => ⟨A.chart (A.indexAt b), A.mem_baseSet_at b, fun p hp g => ?_⟩,
    fun i p g hi => hact i g p hi⟩
  have h1 : proj p ∈ (A.chart (A.indexAt b)).baseSet := (A.chart (A.indexAt b)).mem_source.1 hp
  have h2 : act g p ∈ (A.chart (A.indexAt b)).source :=
    (A.chart (A.indexAt b)).mem_source.2 (by rwa [hproj])
  refine ⟨h2, Prod.ext ?_ (hact _ g p h1)⟩
  exact ((A.chart (A.indexAt b)).coe_fst h2).trans
    ((hproj g p).trans ((A.chart (A.indexAt b)).coe_fst hp).symm)

/-- The columns of an orthogonal matrix are the vectors of the basis that it makes from the standard
basis. -/
theorem precompBasis_basisFun (h : Matrix.orthogonalGroup (Fin n) ℝ) (j l : Fin n) :
    precompBasis h (EuclideanSpace.basisFun (Fin n) ℝ) j l =
      (h : Matrix (Fin n) (Fin n) ℝ) l j := by
  simp [precompBasis, Pi.single_apply]

section Frames

variable (A : PrincipalAtlas G proj ι) (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The charts of the associated vector bundle are isometries on the fibres. -/
theorem norm_localTriv (i : ι) (b : B) (v : (A.associatedBundle ρ).Fiber b) :
    ‖((A.associatedBundle ρ).localTriv i ⟨b, v⟩).2‖ = ‖v‖ :=
  Unitary.norm_map ⟨_, Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    (ρ (A.transition (A.indexAt b) i b)).2⟩ v

/-- The frame of a point `p` stands over the image of `p` in the base. -/
theorem proj_frame (p : P) : (A.frame ρ p).proj = proj p :=
  rfl

/-- In every chart the vectors of the frame of a point `p` have the columns of the matrix `ρ(g)` as
coordinates, where `g` is the coordinate of `p`. -/
theorem localTriv_frame {i : ι} {p : P} (hi : proj p ∈ (A.chart i).baseSet) (j k : Fin n) :
    ((A.associatedBundle ρ).localTriv i ⟨proj p, (A.frame ρ p).basis j⟩).2 k =
      (ρ (A.chart i p).2 : Matrix (Fin n) (Fin n) ℝ) k j := by
  rw [snd_eq_transition_mul A (A.mem_baseSet_at (proj p)) hi, map_mul, Submonoid.coe_mul,
    Matrix.mul_apply]
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) _ (precompBasis _ _ j)) k = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [precompBasis_basisFun]
  rfl

/-- The frame of a point is the standard basis, turned by a matrix. -/
theorem frame_eq_rotate {p : P} {b : B} (h : proj p = b) :
    A.frame ρ p = OrthonormalFrameB.rotate (ρ (A.chart (A.indexAt b) p).2)
      (.mk b (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  subst h
  rfl

/-- The vectors of the frame of a point depend continuously on the point. -/
theorem continuous_frame (hproj : Continuous proj) (j : Fin n) :
    Continuous fun p => (⟨proj p, (A.frame ρ p).basis j⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) (A.associatedBundle ρ).Fiber) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hp := A.mem_baseSet_at (proj p)
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hproj.continuousAt, ?_⟩
  have hs : p ∈ (A.chart (A.indexAt (proj p))).source :=
    (A.chart (A.indexAt (proj p))).mem_source.2 hp
  have hc : ContinuousAt (fun q => WithLp.toLp 2 fun k =>
      (ρ (A.chart (A.indexAt (proj p)) q).2 : Matrix (Fin n) (Fin n) ℝ) k j) p := by
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun k => ?_)
    have h1 : ContinuousAt (fun q => (A.chart (A.indexAt (proj p)) q).2) p :=
      continuous_snd.continuousAt.comp ((A.chart (A.indexAt (proj p))).continuousAt hs)
    exact (continuous_subtype_val.matrix_elem k j).continuousAt.comp
      (ρ.continuous_toFun.continuousAt.comp h1)
  refine hc.congr (Filter.eventually_of_mem ((A.chart (A.indexAt (proj p))).open_source.mem_nhds hs)
    fun q hq => ?_)
  ext k
  exact (localTriv_frame A ρ ((A.chart (A.indexAt (proj p))).mem_source.1 hq) j k).symm

/-- If the homomorphism `G → O(n)` is bijective, then every orthonormal frame of the associated
vector bundle is the frame of exactly one point. -/
theorem bijective_frame (hρ : Function.Bijective ρ) : Function.Bijective (A.frame ρ) := by
  constructor
  · intro p q h
    have h0 : proj q = proj p := (congrArg OrthonormalFrameB.proj h).symm
    rw [frame_eq_rotate A ρ rfl, frame_eq_rotate A ρ h0] at h
    have hp := (A.chart (A.indexAt (proj p))).mem_source.2 (A.mem_baseSet_at (proj p))
    have hq : q ∈ (A.chart (A.indexAt (proj p))).source :=
      (A.chart _).mem_source.2 (by rw [h0]; exact A.mem_baseSet_at (proj p))
    exact (A.chart (A.indexAt (proj p))).injOn hp hq (Prod.ext
      (((A.chart _).coe_fst hp).trans (h0.symm.trans ((A.chart _).coe_fst hq).symm))
      (hρ.1 (OrthonormalFrameB.rotate_left_injective _ h)))
  · intro u
    obtain ⟨h, hu⟩ := (FrameRotateSanity.exists_rotate_eq_iff
      (.mk u.proj (EuclideanSpace.basisFun (Fin n) ℝ)) u).2 rfl
    obtain ⟨g, rfl⟩ := hρ.2 h
    have hb := A.mem_baseSet_at u.proj
    refine ⟨(A.chart (A.indexAt u.proj)).toOpenPartialHomeomorph.symm (u.proj, g), ?_⟩
    rw [frame_eq_rotate A ρ ((A.chart _).proj_symm_apply' hb), (A.chart _).apply_symm_apply' hb, hu]

end Frames

/-- The right action of `G` on a principal bundle becomes the right action of `O(n)` on frames. -/
theorem frame_smul {Q : PrincipalBundle.{u} G B} (A : PrincipalAtlas G Q.proj ι)
    (hA : ∀ i, ∀ p ∈ (A.chart i).source, ∀ g : G, (A.chart i (op g • p)).2 = (A.chart i p).2 * g)
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (g : G) (p : Q.E) :
    A.frame ρ (op g • p) = (A.frame ρ p).rotate (ρ g) := by
  rw [frame_eq_rotate A ρ (Q.proj_smul _ p), frame_eq_rotate A ρ rfl,
    hA _ p ((A.chart _).mem_source.2 (A.mem_baseSet_at _)), map_mul, OrthonormalFrameB.mul_rotate]

/-- The total space of the associated vector bundle is the Borel construction for the action of `G`
on `ℝⁿ` through the homomorphism `ρ`: the class of `(x, v)` has the coordinate `g • v` in every
chart in which `x` has the coordinate `g`. -/
theorem exists_homeomorph_borelConstruction {Q : PrincipalBundle.{u} G B}
    (A : PrincipalAtlas G Q.proj ι)
    (hA : ∀ i, ∀ p ∈ (A.chart i).source, ∀ g : G, (A.chart i (op g • p)).2 = (A.chart i p).2 * g)
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) [MulAction G (EuclideanSpace ℝ (Fin n))]
    (hρ : ∀ (g : G) (v : EuclideanSpace ℝ (Fin n)),
      g • v = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (ρ g) v) :
    ∃ h : Q.BorelConstruction (EuclideanSpace ℝ (Fin n)) ≃ₜ
        TotalSpace (EuclideanSpace ℝ (Fin n)) (A.associatedBundle ρ).Fiber,
      (∀ z, (h z).proj = Q.associatedBundle _ z) ∧
        ∀ (i : ι) (x : Q.E) (v : EuclideanSpace ℝ (Fin n)), Q.proj x ∈ (A.chart i).baseSet →
          ((A.associatedBundle ρ).localTriv i (h (mk Q (x, v)))).2 =
            (A.chart i x).2 • v := by
  have hc : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have : ContinuousSMul G (EuclideanSpace ℝ (Fin n)) := ⟨by
    simp only [hρ]
    exact (hc.comp (continuous_subtype_val.comp (ρ.continuous_toFun.comp continuous_fst))).clm_apply
      continuous_snd⟩
  choose t ht ht' using fun i =>
    PrincipalBundle.BorelConstructionSanity.exists_trivialization_apply_mk
      (F := EuclideanSpace ℝ (Fin n)) (A.chart i) (hA i)
  let q := Q.associatedBundle (EuclideanSpace ℝ (Fin n))
  let Z := A.associatedBundle ρ
  let f (z : Q.BorelConstruction (EuclideanSpace ℝ (Fin n))) :
      TotalSpace (EuclideanSpace ℝ (Fin n)) Z.Fiber := ⟨q z, (t (A.indexAt (q z)) z).2⟩
  have hf (i : ι) (x : Q.E) (v : EuclideanSpace ℝ (Fin n)) (hx : Q.proj x ∈ (A.chart i).baseSet) :
      (Z.localTriv i (f (mk Q (x, v)))).2 =
        (A.chart i x).2 • v := by
    have hk := A.mem_baseSet_at (Q.proj x)
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (ρ (A.transition (A.indexAt (Q.proj x)) i (Q.proj x)))
      (t (A.indexAt (Q.proj x)) (mk Q (x, v))).2 = _
    rw [ht' _ x v hk, ← hρ, smul_smul, ← snd_eq_transition_mul A hk hx]
  have hf' (i : ι) (z) (hz : q z ∈ (A.chart i).baseSet) : Z.localTriv i (f z) = t i z := by
    obtain ⟨⟨x, v⟩, rfl⟩ := PrincipalBundle.BorelConstructionSanity.surjective_mk Q z
    rw [ht' i x v hz]
    exact Prod.ext rfl (hf i x v hz)
  have hf'' (i : ι) (z) (hz : q z ∈ (A.chart i).baseSet) :
      (t i).toOpenPartialHomeomorph.symm (Z.localTriv i (f z)) = z := by
    rw [hf' i z hz]
    exact (t i).left_inv ((t i).mem_source.2 (by rwa [ht]))
  let g (w : TotalSpace (EuclideanSpace ℝ (Fin n)) Z.Fiber) :
      Q.BorelConstruction (EuclideanSpace ℝ (Fin n)) :=
    (t (A.indexAt w.proj)).toOpenPartialHomeomorph.symm (Z.localTriv (A.indexAt w.proj) w)
  have hg (w) : q (g w) = w.proj := (t _).proj_symm_apply' (by rw [ht]; exact A.mem_baseSet_at _)
  have hfg (w) : f (g w) = w := by
    have h1 := A.mem_baseSet_at w.proj
    refine (Z.localTriv (A.indexAt w.proj)).injOn ((Z.mem_localTriv_source _ _).2 ?_)
      ((Z.mem_localTriv_source _ _).2 h1) ?_
    · exact (hg w).symm ▸ h1
    · refine (hf' _ _ (by rwa [hg])).trans ((t _).apply_symm_apply ((t _).mem_target.2 ?_))
      rwa [ht]
  have hgf (z) : g (f z) = z := hf'' _ z (A.mem_baseSet_at (q z))
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_, ?_⟩, fun _ => rfl, hf⟩
  · refine continuous_iff_continuousAt.2 fun z => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨q.continuous.continuousAt, ?_⟩
    have hz := A.mem_baseSet_at (q z)
    have h1 : ContinuousAt (fun y => (t (A.indexAt (q z)) y).2) z :=
      continuous_snd.continuousAt.comp ((t (A.indexAt (q z))).continuousAt
        ((t _).mem_source.2 (by rwa [ht])))
    exact h1.congr (Filter.eventually_of_mem
      (((A.chart (A.indexAt (q z))).open_baseSet.preimage q.continuous).mem_nhds hz)
      fun y hy => (congrArg Prod.snd (hf' _ y hy)).symm)
  · refine continuous_iff_continuousAt.2 fun w => ?_
    have hw := A.mem_baseSet_at w.proj
    have h1 : ContinuousAt (fun y => (t (A.indexAt w.proj)).toOpenPartialHomeomorph.symm
        (Z.localTriv (A.indexAt w.proj) y)) w :=
      ((t (A.indexAt w.proj)).toOpenPartialHomeomorph.continuousAt_symm
        ((t _).mem_target.2 (by rwa [ht]))).comp
          ((Z.localTriv (A.indexAt w.proj)).continuousAt ((Z.mem_localTriv_source _ _).2 hw))
    refine h1.congr (Filter.eventually_of_mem (((A.chart (A.indexAt w.proj)).open_baseSet.preimage
      (FiberBundle.continuous_proj _ _)).mem_nhds hw) fun y hy => ?_)
    have h2 := hf'' (A.indexAt w.proj) (g y) (by rw [hg]; exact hy)
    rwa [hfg] at h2

section Moebius

open PrincipalBundle (realLine signAction)

/-- The homomorphism from the integers to `O(1)` that sends `1` to `-1`. -/
noncomputable def signRep : Multiplicative ℤ →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨zpowersHom _ (-1), continuous_of_discreteTopology⟩

/-- The real line is a principal bundle over the circle for the group of the integers.  For the
homomorphism to `O(1)` that sends `1` to `-1` its associated vector bundle is the Möbius band: no
homeomorphism of the total space onto the product of the circle and the line keeps the zero
section. -/
theorem not_exists_homeomorph_prod {ι : Type*}
    (A : PrincipalAtlas (Multiplicative ℤ) realLine.proj ι)
    (hA : ∀ i, ∀ p ∈ (A.chart i).source, ∀ g, (A.chart i (op g • p)).2 = (A.chart i p).2 * g) :
    ¬ ∃ h : TotalSpace (EuclideanSpace ℝ (Fin 1)) (A.associatedBundle signRep).Fiber ≃ₜ
      UnitAddCircle × ℝ, ∀ w, (h w).2 = 0 ↔ w.2 = 0 := by
  rintro ⟨h, hh⟩
  let _ := signAction
  have hsign (g : Multiplicative ℤ) (v : EuclideanSpace ℝ (Fin 1)) :
      g • v = Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (signRep g) v := by
    change _ = Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) ^ g.toAdd : Matrix.orthogonalGroup (Fin 1) ℝ) v
    ext j
    change (((-1 : ℝˣ) ^ g.toAdd : ℝˣ) : ℝ) * v j = _
    rcases Int.even_or_odd g.toAdd with h | h
    · rw [h.neg_one_zpow, h.neg_one_zpow]
      simp
    · rw [h.neg_one_zpow, h.neg_one_zpow, Units.val_neg, Units.val_one, neg_one_mul]
      change -v j = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec v.ofLp j
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  obtain ⟨k, -, hk⟩ := exists_homeomorph_borelConstruction A hA signRep hsign
  let φ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x => WithLp.toLp 2 fun _ => x
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => by
        ext j
        exact congrArg _ (Subsingleton.elim 0 j)
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
      continuous_invFun := PiLp.continuous_apply 2 _ 0 }
  have hq (F : Type) [TopologicalSpace F] [MulAction (Multiplicative ℤ) F] :
      Topology.IsQuotientMap (mk realLine : realLine.E × F → realLine.BorelConstruction F) :=
    PrincipalBundle.BorelConstructionSanity.isQuotientMap_mk realLine
  let e : realLine.BorelConstruction ℝ ≃ₜ realLine.BorelConstruction (EuclideanSpace ℝ (Fin 1)) :=
    { toFun := Quot.map (Prod.map id φ) (by
        rintro _ _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩)
      invFun := Quot.map (Prod.map id φ.symm) (by
        rintro _ _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩)
      left_inv := by
        rintro ⟨x, v⟩
        exact congrArg (fun v => mk realLine (x, v)) (φ.symm_apply_apply v)
      right_inv := by
        rintro ⟨x, v⟩
        exact congrArg (fun v => mk realLine (x, v)) (φ.apply_symm_apply v)
      continuous_toFun := (hq ℝ).continuous_iff.2
        ((hq (EuclideanSpace ℝ (Fin 1))).continuous.comp (continuous_id.prodMap φ.continuous))
      continuous_invFun := (hq (EuclideanSpace ℝ (Fin 1))).continuous_iff.2
        ((hq ℝ).continuous.comp (continuous_id.prodMap φ.symm.continuous)) }
  refine PrincipalBundle.BorelConstructionSanity.moebius_not_exists_homeomorph_prod
    ⟨e.trans (k.trans h), fun z => (hh (k (e z))).trans ?_⟩
  obtain ⟨⟨x, v⟩, rfl⟩ := PrincipalBundle.BorelConstructionSanity.surjective_mk realLine z
  have h1 : ‖(k (e (mk realLine (x, v)))).2‖ = ‖φ v‖ :=
    ((norm_localTriv A signRep (A.indexAt (realLine.proj x)) _ _).symm.trans (congrArg _
      ((hk _ x (φ v) (A.mem_baseSet_at _)).trans (hsign _ _)))).trans
        (Unitary.norm_map ⟨_, Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ))
          (signRep _).2⟩ (φ v))
  have h3 : (k (e (mk realLine (x, v)))).2 = 0 ↔ v = 0 := by
    rw [← norm_eq_zero, h1, norm_eq_zero]
    exact ⟨fun h => congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h, fun h => by rw [h]; rfl⟩
  refine h3.trans ⟨fun hv => ⟨x, by rw [hv]⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨n, -, hn⟩ :=
    (PrincipalBundle.BorelConstructionSanity.moebius_mk_eq_mk_iff t 0 x v).1 ht.symm
  rwa [mul_zero] at hn

end Moebius

end Published3.PrincipalAtlasSanity
