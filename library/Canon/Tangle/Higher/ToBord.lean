import Canon.Bordism.Higher.Framed
import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.Analysis.InnerProductSpace.ProjectionTransport
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Tangle.Higher.Squash
import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.Tangle.Higher.Tang

/-!
# Framed tangles as framed bordisms

The framed `k`-dimensional tangles in `ℝ^m × ℝ^k` map to the framed bordisms, as `E_m`-monoidal
`(∞, k)`-categories: forget the embedding.  In delooped form this is a map from `Tang 0 m k` to
the `E_m`-monoidal structure under the `Γ`-object of framed bordisms, which sends a tangle to the
tuple of its parts between the intervals of the first `m` directions.  The coordinates of
`ℝ^m` are squashed into `(-1, 1)` so that the parts are bordisms with bounded embeddings, and
the tangential framing is the transport of the tangent space along the complements of the planes
of the framing of the tangle.

## Main definitions

* `HigherTangle.TangSimplex.tangentFrame σ x`: the transport of a vector at a point of a tangle to
  `ℝ^k`.
* `HigherTangle.TangSimplex.framedPiece σ c`: the squashed piece of a cell with this framing.
* `HigherTangle.TangSimplex.bordTuple σ`: the tuple of the framed pieces.
* `HigherTangle.Tang.toBord m k`: the map.
-/

open CategoryTheory Bundle

namespace HigherTangle

open HigherBord HigherCat InfinityCat

/-! ### The framing of a piece -/

section Framing

variable {m k l : ℕ} {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l)

/-- The path of the orthogonal projections onto the complements of the planes of the framing at a
point. -/
noncomputable def TangSimplex.complPath (x : σ.M) (t : unitInterval) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) :=
  1 - ((σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ t).1

/-- The paths of complements are jointly continuous. -/
theorem TangSimplex.continuous_complPath : Continuous ↿σ.complPath := by
  have h : Continuous fun p : σ.M × unitInterval =>
      ((⟨(euclid 0 (m + k) (p.1.1.1, p.1.1.2.1), p.1.1.2.2), euclid_mem_fibre p.1.2⟩ :
        {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) × ExtSimplex l //
          q.1 ∈ fibre σ.M q.2}), p.2) :=
    (Continuous.subtype_mk (((euclid 0 (m + k)).continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
      ).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
          _).prodMk continuous_snd
  exact continuous_const.sub (continuous_subtype_val.comp (σ.continuous_framing.comp h))

/-- The values of a path of complements are idempotent. -/
theorem TangSimplex.isIdempotentElem_complPath (x : σ.M) (t : unitInterval) :
    IsIdempotentElem (σ.complPath x t) :=
  ((σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ t).2.1.isIdempotentElem.one_sub

/-- The path of complements at a point is continuous. -/
theorem TangSimplex.continuous_complPath_apply (x : σ.M) : Continuous (σ.complPath x) :=
  σ.continuous_complPath.comp (continuous_const.prodMk continuous_id)

/-- A vector at a point of a tangle, transported along the path of complements, read in the last
`k` coordinates. -/
noncomputable def TangSimplex.tangentFrame (x : σ.M) :
    ((Fin 0 → ℝ) × (Fin (m + k) → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j => PiLp.proj 2 (fun _ : Fin 0 ⊕ Fin (m + k) => ℝ)
      (Sum.inr (Fin.natAdd m j))).comp
        ((ProjectionPath.transport (σ.complPath x)).comp
          (euclid 0 (m + k)).toContinuousLinearMap))

/-- The transport depends continuously on the point. -/
theorem TangSimplex.continuous_tangentFrame : Continuous σ.tangentFrame :=
  continuous_const.clm_comp (continuous_const.clm_comp
    ((ProjectionPath.continuous_transport σ.continuous_complPath
      σ.isIdempotentElem_complPath).clm_comp continuous_const))

/-- The transport is injective on the vertical tangent space. -/
theorem TangSimplex.tangentFrame_eq_zero (x : σ.M) {u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)}
    (hu : u ∈ verticalSpace σ.M x) (h : σ.tangentFrame x u = 0) : u = 0 := by
  have h0 : σ.complPath x 0 (euclid 0 (m + k) u) = euclid 0 (m + k) u := by
    simp [TangSimplex.complPath, σ.framing_zero_apply x.2 hu]
  refine (euclid 0 (m + k)).map_eq_zero_iff.1 (ProjectionPath.transport_eq_zero
    (σ.continuous_complPath_apply x) (σ.isIdempotentElem_complPath x) h0 ?_)
  refine σ.eq_zero_of_framing_one _ ⟨_, euclid_mem_fibre x.2⟩ ?_ fun j =>
    congrArg (fun z : EuclideanSpace ℝ (Fin k) => z j) h
  have h1 := ProjectionPath.apply_transport (σ.continuous_complPath_apply x)
    (σ.isIdempotentElem_complPath x) (euclid 0 (m + k) u)
  rwa [TangSimplex.complPath, sub_apply, one_apply_eq_self,
    sub_eq_self] at h1

variable (c : ∀ i, Fin (K (Fin.castAdd k i)))

/-- The point of the family under a point of a squashed piece. -/
theorem TangSimplex.unsquashTotal_mem (y : (σ.squashPiece c).M) :
    unsquashTotal y.1 ∈ σ.piece c ∧ squashTotal (unsquashTotal y.1) = y.1 := by
  obtain ⟨x, hx, he⟩ := y.2
  rw [← he, unsquashTotal_squashTotal]
  exact ⟨hx, rfl⟩

/-- The framing of a squashed piece on a vector at a point. -/
noncomputable def TangSimplex.pieceFrame (y : (σ.squashPiece c).M) :
    ((Fin m → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (σ.tangentFrame ⟨unsquashTotal y.1, (σ.unsquashTotal_mem c y).1.1⟩).toLinearMap ∘ₗ
    unsquashVec y.1.1

/-- The framing of a squashed piece is injective on the vertical tangent space. -/
theorem TangSimplex.injective_pieceFrame (y : (σ.squashPiece c).M) :
    Function.Injective ((σ.pieceFrame c y).domRestrict (verticalSpace (σ.squashPiece c).M y)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, hu⟩ h
  obtain ⟨hx, he⟩ := σ.unsquashTotal_mem c y
  have hy : ∀ i, y.1.1 i ^ 2 < 1 := fun i => by
    rw [← he]
    exact squash_sq_lt_one _
  have hu' : unsquashVec y.1.1 u ∈ verticalSpace σ.M (unsquashTotal y.1) := by
    have := (σ.mem_verticalSpace_squashPiece c hx u).1 (by rwa [he])
    rwa [he] at this
  have h0 := σ.tangentFrame_eq_zero ⟨_, hx.1⟩ hu' h
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · have := congrFun (congrArg Prod.snd h0) (Fin.castAdd k i)
    rw [unsquashVec_castAdd] at this
    exact (mul_eq_zero.1 this).resolve_left (deriv_unsquash_ne_zero (hy i))
  · have := congrFun (congrArg Prod.snd h0) (Fin.natAdd m j)
    rwa [unsquashVec_natAdd] at this

/-- The framing of a squashed piece is continuous in the point and the vector. -/
theorem TangSimplex.continuous_pieceFrame :
    Continuous fun q : (σ.squashPiece c).M × ((Fin m → ℝ) × (Fin k → ℝ)) =>
      σ.pieceFrame c q.1 q.2 := by
  have hmem : ∀ (y : (σ.squashPiece c).M) i, y.1.1 i ∈ {w : ℝ | w ^ 2 < 1} := fun y i => by
    obtain ⟨x, -, he⟩ := y.2
    rw [← he]
    exact squash_sq_lt_one _
  have hopen : IsOpen {w : ℝ | w ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
  have hcoord : ∀ i, Continuous fun q : (σ.squashPiece c).M × ((Fin m → ℝ) × (Fin k → ℝ)) =>
      q.1.1.1 i := fun i => (continuous_apply i).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have hun : Continuous fun q : (σ.squashPiece c).M × ((Fin m → ℝ) × (Fin k → ℝ)) =>
      (⟨unsquashTotal q.1.1, (σ.unsquashTotal_mem c q.1).1.1⟩ : σ.M) := by
    refine Continuous.subtype_mk (continuous_const.prodMk ((continuous_pi fun i => ?_).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))) _
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact contDiffOn_unsquash.continuousOn.comp_continuous (hcoord i) fun q => hmem q.1 i
    | right j =>
      simp only [Fin.addCases_right]
      exact (continuous_apply j).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have hvec : Continuous fun q : (σ.squashPiece c).M × ((Fin m → ℝ) × (Fin k → ℝ)) =>
      unsquashVec q.1.1.1 q.2 := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    induction i using Fin.addCases with
    | left i =>
      simp only [LinearMap.pi_apply, Fin.addCases_left, LinearMap.smul_apply]
      exact ((contDiffOn_unsquash.continuousOn_deriv_of_isOpen hopen
        (by simp)).comp_continuous (hcoord i) fun q => hmem q.1 i).mul
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    | right j =>
      simp only [LinearMap.pi_apply, Fin.addCases_right]
      exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  exact (σ.continuous_tangentFrame.comp hun).clm_apply hvec

/-- The framing of a squashed piece at a point, as an isomorphism. -/
noncomputable def TangSimplex.pieceTriv (y : (σ.squashPiece c).M) :
    verticalSpace (σ.squashPiece c).M y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.linearEquivOfInjective
    ((σ.pieceFrame c y).domRestrict (verticalSpace (σ.squashPiece c).M y))
    (σ.injective_pieceFrame c y)
    (((σ.squashPiece c).finrank_verticalSpace y.2).trans finrank_euclideanSpace_fin.symm)

/-- The isomorphism of a squashed piece at a point is its framing there. -/
theorem TangSimplex.pieceTriv_apply (y : (σ.squashPiece c).M)
    (u : verticalSpace (σ.squashPiece c).M y) : σ.pieceTriv c y u = σ.pieceFrame c y u.1 := by
  rw [TangSimplex.pieceTriv, LinearMap.linearEquivOfInjective_apply]
  rfl

/-- The isomorphisms of a squashed piece form a continuous map. -/
theorem TangSimplex.continuous_pieceTriv :
    Continuous fun q : verticalBundle (σ.squashPiece c).M =>
      σ.pieceTriv c ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ := by
  have h : Continuous fun q : verticalBundle (σ.squashPiece c).M =>
      ((⟨q.1.1, q.2.1⟩ : (σ.squashPiece c).M), q.1.2) :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) fun p => p.2.1).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have e : ∀ q : verticalBundle (σ.squashPiece c).M,
      σ.pieceTriv c ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ = σ.pieceFrame c ⟨q.1.1, q.2.1⟩ q.1.2 :=
    fun q => σ.pieceTriv_apply c _ _
  have hF := σ.continuous_pieceFrame c
  generalize hG : (fun p : (σ.squashPiece c).M × ((Fin m → ℝ) × (Fin k → ℝ)) =>
    σ.pieceFrame c p.1 p.2) = G at hF
  refine (hF.comp h).congr fun q => ?_
  rw [e, ← hG, Function.comp_apply]

/-- A piece of a family of tangles as a family of framed bordisms embedded in `ℝ^m × ℝ^k`. -/
noncomputable def TangSimplex.framedPiece :
    StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) m k k
      (fun j => K (Fin.natAdd m j)) l :=
  StrSimplex.ofContinuous (σ.squashPiece c) (fun _ => PUnit.unit) continuous_const
    (fun y => σ.pieceTriv c y)
    ((FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) PUnit.unit).comp
        (σ.continuous_pieceTriv c))

/-- The value of the framing of a piece. -/
theorem TangSimplex.framedPiece_triv (y : (σ.framedPiece c).M)
    (u : verticalSpace (σ.framedPiece c).M y) :
    (σ.framedPiece c).triv y u = σ.pieceFrame c y u.1 :=
  σ.pieceTriv_apply c y u

end Framing

/-! ### The pieces under the structure maps -/

section Pieces

variable {m k : ℕ} {K K' : Fin (m + k) → SimplexCategory}

/-- A cell goes to `d` under the cut of a map exactly when Segal's functor says so in every
entry. -/
theorem cutCell_eq_some_iff {n : ℕ} {X Y : DeltaN.{0} n} (f : X ⟶ Y) (c : DeltaN.Cell Y.shape)
    (d : DeltaN.Cell X.shape) :
    DeltaN.cutCell f c = some d ↔
      ∀ i, cutIndex (f i).toOrderHom (c i).succ = (d i).succ := by
  rw [DeltaN.cutCell]
  split
  next h =>
    simp only [Option.some.injEq, funext_iff]
    refine forall_congr' fun i => ?_
    exact ⟨fun e => (Fin.succ_pred _ _).symm.trans (congrArg Fin.succ e),
      fun e => Fin.succ_injective _ ((Fin.succ_pred _ _).trans e)⟩
  next h =>
    exact ⟨fun h' => (nomatch h'),
      fun h' => absurd (fun i e => Fin.succ_ne_zero (d i) ((h' i).symm.trans e)) h⟩

variable {l : ℕ} (σ : TangSimplex 0 m k (fun i => (K i).len) l)

/-- A point of a family with a vertical vector, moved to the graph space of framed bordisms. -/
noncomputable def TangSimplex.bordPoint (x : σ.M) (u : (Fin m → ℝ) × (Fin k → ℝ)) :
    GraphInf (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l :=
  (((squashTotal x.1).toInf, (extendZero m u.1, u.2)),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit
      (σ.tangentFrame x (unsquashVec (squashTotal x.1).1 u)))

/-- The graph of a framed piece. -/
theorem TangSimplex.mem_graphInf_framedPiece {c : ∀ i, Fin (K (Fin.castAdd k i)).len}
    {z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l} :
    z ∈ (σ.framedPiece c).graphInf ↔ ∃ (x : σ.M) (u : (Fin m → ℝ) × (Fin k → ℝ)),
      x.1 ∈ σ.piece c ∧ unsquashVec (squashTotal x.1).1 u ∈ verticalSpace σ.M x.1 ∧
        σ.bordPoint x u = z := by
  constructor
  · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
    obtain ⟨x, hx, hxy : squashTotal x = y⟩ := hy
    subst hxy
    refine ⟨⟨x, hx.1⟩, u, hx, (σ.mem_verticalSpace_squashPiece c hx u).1 hu, ?_⟩
    refine Prod.ext rfl (congrArg (TotalSpace.mk' _ PUnit.unit) ?_)
    refine Eq.trans ?_ (σ.framedPiece_triv c ⟨_, x, hx, rfl⟩ ⟨u, hu⟩).symm
    exact (congrArg (fun y : σ.M => σ.tangentFrame y (unsquashVec (squashTotal x).1 u))
      (Subtype.ext (unsquashTotal_squashTotal x))).symm
  · rintro ⟨⟨x, hxM⟩, u, hx, hu, rfl⟩
    refine ⟨⟨(squashTotal x, u), ⟨x, hx, rfl⟩, (σ.mem_verticalSpace_squashPiece c hx u).2 hu⟩,
      Prod.ext rfl (congrArg (TotalSpace.mk' _ PUnit.unit) ?_)⟩
    refine (σ.framedPiece_triv c ⟨_, x, hx, rfl⟩
      ⟨u, (σ.mem_verticalSpace_squashPiece c hx u).2 hu⟩).trans ?_
    exact congrArg (fun y : σ.M => σ.tangentFrame y (unsquashVec (squashTotal x).1 u))
      (Subtype.ext (unsquashTotal_squashTotal x))

/-- The manifolds under the framed pieces are disjoint. -/
theorem TangSimplex.disjoint_framedPiece {c d : ∀ i, Fin (K (Fin.castAdd k i)).len} (h : c ≠ d) :
    Disjoint (GraphInf.support _ _ (σ.framedPiece c).graphInf)
      (GraphInf.support _ _ (σ.framedPiece d).graphInf) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, hz, rfl⟩ ⟨_, hz', he⟩
  obtain ⟨x, u, hx, -, rfl⟩ := (σ.mem_graphInf_framedPiece).1 hz
  obtain ⟨y, v, hy, -, rfl⟩ := (σ.mem_graphInf_framedPiece).1 hz'
  have hxy : y.1 = x.1 := by
    have := congrArg unsquashTotal (Total.toInf_injective
      (show (squashTotal y.1).toInf = (squashTotal x.1).toInf from he))
    rwa [unsquashTotal_squashTotal, unsquashTotal_squashTotal] at this
  exact h ((σ.existsUnique_piece x.2).unique hx (hxy ▸ hy))

/-- Pulling back the parameter pulls the framed pieces back. -/
theorem TangSimplex.graphInf_framedPiece_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (c : ∀ i, Fin (K (Fin.castAdd k i)).len) :
    ((σ.spatial f).framedPiece c).graphInf = GraphInf.map f ⁻¹' (σ.framedPiece c).graphInf := by
  ext z
  rw [Set.mem_preimage, TangSimplex.mem_graphInf_framedPiece, TangSimplex.mem_graphInf_framedPiece]
  constructor
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨Total.map f x.1, x.2⟩, u, ⟨x.2, hx.2⟩,
      (σ.toPBordSimplex.verticalSpace_spatial f x.1 x.2).le hu, rfl⟩
  · rintro ⟨x, u, hx, hu, he⟩
    obtain ⟨⟨y, w⟩, e⟩ := z
    have hy : (squashTotal x.1).toInf = TotalInf.map f y := congrArg (fun z => z.1.1) he
    have hmap : Total.map f (x.1.1, x.1.2.1, y.2.2) = x.1 := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact (congrArg (fun z => z.2.2) hy).symm
    have hxM : Total.map f (x.1.1, x.1.2.1, y.2.2) ∈ σ.M := by rw [hmap]; exact x.2
    refine ⟨⟨(x.1.1, x.1.2.1, y.2.2), hxM⟩, u, ⟨hxM, ?_⟩, ?_, ?_⟩
    · intro i
      have h1 := hx.2 i
      rw [← hmap] at h1
      exact h1
    · refine (σ.toPBordSimplex.verticalSpace_spatial f (x.1.1, x.1.2.1, y.2.2) hxM).ge ?_
      rw [hmap]
      exact hu
    · refine Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1) hy :) (Prod.ext ?_ rfl))
        (congrArg (fun z => z.1.2) he :)) ?_
      · exact (congrArg (fun z => z.2.1) hy :)
      · refine Eq.trans ?_ (congrArg (fun z => z.2) he)
        refine congrArg (TotalSpace.mk' _ PUnit.unit) ?_
        exact congrArg (fun y : σ.M => σ.tangentFrame y (unsquashVec (squashTotal x.1).1 u))
          (a₁ := ⟨_, hxM⟩) (a₂ := x) (Subtype.ext hmap)

/-- Selecting intervals unites the framed pieces along Segal's functor and cuts them down to the
new box of the last `k` directions. -/
theorem TangSimplex.graphInf_framedPiece_reindex (g : K' ⟶ K)
    (d : DeltaN.Cell ((headIndex m k).obj K')) :
    ((σ.reindex fun i => (g i).toOrderHom).framedPiece d).graphInf =
      {z | (∃ c, DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map g) c = some d ∧
          z ∈ (σ.framedPiece c).graphInf) ∧
        z.1.1.2 ∈ boxFamily fun j => (σ.I (Fin.natAdd m j)).reindex
          (g (Fin.natAdd m j)).toOrderHom} := by
  ext z
  refine (TangSimplex.mem_graphInf_framedPiece _).trans ?_
  have hgap : ∀ (x : Total 0 (m + k) l) (c : DeltaN.Cell ((headIndex m k).obj K)),
      x ∈ σ.piece c → ∀ i : Fin m,
        (((σ.I (Fin.castAdd k i)).reindex (g (Fin.castAdd k i)).toOrderHom).InGap (d i)
          x.2.2 (x.2.1 (Fin.castAdd k i)) ↔
        cutIndex (g (Fin.castAdd k i)).toOrderHom (c i).succ = (d i).succ) := by
    intro x c hx i
    exact IntSimplex.inGap_reindex_iff _ _ (hx.2 i) (d i)
  constructor
  · rintro ⟨⟨x, hxM, hbox⟩, u, hx, hu, rfl⟩
    obtain ⟨c, he, -⟩ := σ.existsUnique_piece hxM
    refine ⟨⟨c, (cutCell_eq_some_iff _ _ _).2 fun i => (hgap x c he i).1 (hx.2 i),
      σ.mem_graphInf_framedPiece.2 ⟨⟨x, hxM⟩, u, he,
        (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i).toOrderHom) hbox).le hu,
        rfl⟩⟩, fun j => hbox (Fin.natAdd m j)⟩
  · rintro ⟨⟨c, hcd, hz⟩, htail⟩
    have hcd := (cutCell_eq_some_iff _ _ _).1 hcd
    obtain ⟨x, u, hx, hu, rfl⟩ := σ.mem_graphInf_framedPiece.1 hz
    have hd : ∀ i : Fin m, ((σ.I (Fin.castAdd k i)).reindex
        (g (Fin.castAdd k i)).toOrderHom).InGap (d i) x.1.2.2
          (x.1.2.1 (Fin.castAdd k i)) := by
      intro i
      exact (hgap x.1 c hx i).2 (hcd i)
    have hbox : x.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i).toOrderHom := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        exact ⟨((IntSimplex.a_mono _ 0 _ (Fin.zero_le _) _).trans_lt (IntSimplex.lt _ _ _)).trans
            (hd i).1,
          ((hd i).2.trans (IntSimplex.lt _ _ _)).trans_le
            (IntSimplex.b_mono _ _ _ (Fin.le_last _) _)⟩
      | right j => exact htail j
    exact ⟨⟨x.1, x.2, hbox⟩, u, ⟨⟨x.2, hbox⟩, hd⟩,
      (verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i).toOrderHom) hbox).ge hu, rfl⟩

end Pieces

/-! ### The tuple of the pieces -/

section Tuple

variable {m k l : ℕ} {K K' : Fin (m + k) → SimplexCategory}
  (σ : TangSimplex 0 m k (fun i => (K i).len) l)

/-- The tuple of the framed pieces of a family of tangles, one for each cell. -/
noncomputable def TangSimplex.bordTuple :
    StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
      (DeltaN.numCells ((headIndex m k).obj K)) (fun j => ((tailIndex m k).obj K j).len) l :=
  ⟨(fun j => σ.I (Fin.natAdd m j), fun β =>
      (σ.framedPiece ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β)).graphInf),
    ⟨m, fun _ => ⟨_, rfl, rfl⟩⟩,
    fun _ _ h => σ.disjoint_framedPiece fun e => h ((DeltaN.cellEquiv _).symm.injective e)⟩

/-- The tuple is natural in the parameter. -/
theorem TangSimplex.bordTuple_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (σ.spatial f).bordTuple = σ.bordTuple.spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => σ.graphInf_framedPiece_spatial f _))

/-- Selecting intervals acts on the tuple through Segal's functor and the selection in the last
`k` directions. -/
theorem TangSimplex.bordTuple_reindex (g : K' ⟶ K) :
    (σ.reindex fun i => (g i).toOrderHom).bordTuple =
      (σ.bordTuple.gamma (FinPtd.toGamma.{0}.map ((DeltaN.cut.{0} m).map
        ((headIndex m k ⋙ DeltaN.lift.{0} m).map g).op)).hom.toFun).reindex
          fun j => (((tailIndex m k).map g) j).toOrderHom := by
  refine Subtype.ext (Prod.ext rfl (funext fun d => ?_))
  refine (σ.graphInf_framedPiece_reindex g _).trans (Set.ext fun z => and_congr ?_ Iff.rfl)
  simp only [StableStrTuple.gamma, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨c, hc, hz⟩ => ⟨DeltaN.cellEquiv _ c, ?_, ?_⟩,
    fun ⟨β, hβ, hz⟩ => ⟨(DeltaN.cellEquiv _).symm β, ?_, hz⟩⟩
  · have hd := (congrArg (DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map g))
      ((DeltaN.cellEquiv _).symm_apply_apply c)).trans hc
    exact (congrArg (fun o => (Option.map (DeltaN.cellEquiv _) o).elim 0 Fin.succ) hd).trans
      (congrArg Fin.succ ((DeltaN.cellEquiv _).apply_symm_apply d))
  · exact (congrArg (fun e => z ∈ (σ.framedPiece e).graphInf)
      ((DeltaN.cellEquiv _).symm_apply_apply c)).mpr hz
  · change ((DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map g)
      ((DeltaN.cellEquiv _).symm β)).map (DeltaN.cellEquiv _)).elim 0 Fin.succ = d.succ at hβ
    generalize DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map g)
      ((DeltaN.cellEquiv _).symm β) = o at hβ ⊢
    cases o with
    | none => exact absurd hβ (Fin.succ_ne_zero d).symm
    | some e =>
      exact congrArg some ((DeltaN.cellEquiv _).eq_symm_apply.2 (Fin.succ_injective _ hβ))

end Tuple

/-- The map from the framed `k`-dimensional tangles in `ℝ^m × ℝ^k` to the framed bordisms, between
their delooped `E_m`-monoidal structures.  At the level `(a₁, …, a_m, b)` a family of tangles goes
to the tuple indexed by the cells of `(a₁, …, a_m)`: the entry of a cell is the part of the family
in its gaps, embedded in `ℝ^m × ℝ^k` by `u ↦ u / √(1 + u²)` in each of the first `m` coordinates,
with the intervals of the last `k` directions.  The homotopy of the framing gives, through the
orthogonal complements of its planes, a path of `k`-planes from the tangent space to `0 × ℝ^k`;
transport along it, by finitely many orthogonal projections between nearby planes, is the framing
of the bordism.

See more: ayala-francis-cobordism-hypothesis p.28
Convention: the projection forgetting the ambient space, for each codimension m, as a map of E_m-monoidal (∞, k)-categories in delooped form, on all levels; bordisms keep an embedding in ℝ^∞, first m coordinates squashed into (-1,1); φ is transport along complements of the nullhomotopy of the normal Gauss map. -/
noncomputable def Tang.toBord (m k : ℕ) : Tang 0 m k ⟶ underlyingEm m (PBordFrGamma k k) where
  app K :=
    { app := fun _ => TypeCat.ofHom fun σ => TangSimplex.bordTuple (K := K.unop) σ
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.bordTuple_spatial (K := K.unop) σ f.unop.toOrderHom }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.bordTuple_reindex (K := K.unop) σ g.unop

end HigherTangle
