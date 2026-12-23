import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomClosed
import Canon.Other.Proofs.StableHomotopy.MadsenTillmann

/-!
# Thom spaces over the stages of Milnor's join

For a datum with group `K` over `O(ι)`, the stage `L` of Milnor's construction is the join of
`L + 1` copies of `K`. It carries an equivariant frame in `(ℝ^ι)^(L + 1)`, whose block `i` is the
matrix of the `i`th group coordinate times the root of its height. The Thom space of the complement
of this frame over the `N`-orbits is compact.

## Main definitions

* `Canon.StableHomotopy.JoinStage`, with `Canon.StableHomotopy.JoinStage.toUniversal`
* `Canon.StableHomotopy.ThomDatum.stageFrame`, `Canon.StableHomotopy.ThomDatum.StageThom`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology
open scoped unitInterval

/-- The join of `L + 1` copies of `G`: tuples of points of the cone whose heights add up to one. -/
abbrev JoinStage (G : Type) (L : ℕ) : Type :=
  {x : Fin (L + 1) → Cone G // ∑ i, (Cone.height (x i) : ℝ) = 1}

namespace JoinStage

variable {G : Type} {L : ℕ}

instance [Group G] : MulAction G (JoinStage G L) where
  smul g x := ⟨fun i => Cone.map (g * ·) (x.1 i), by simpa using x.2⟩
  one_smul x := Subtype.ext (funext fun i => by
    change Cone.map ((1 : G) * ·) (x.1 i) = x.1 i
    induction x.1 i using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (one_mul a.2)))
  mul_smul g h x := Subtype.ext (funext fun i => by
    change Cone.map (g * h * ·) (x.1 i) = Cone.map (g * ·) (Cone.map (h * ·) (x.1 i))
    induction x.1 i using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (mul_assoc g h a.2)))

theorem smul_coe [Group G] (g : G) (x : JoinStage G L) (i : Fin (L + 1)) :
    (g • x).1 i = Cone.map (g * ·) (x.1 i) := rfl

/-- The vertex at the unit of the first copy of `G`. -/
def point [One G] : JoinStage G L :=
  ⟨fun i => Cone.mk (if i = 0 then 1 else 0) 1, by simp [apply_ite Subtype.val]⟩

variable [TopologicalSpace G]

instance [CompactSpace G] : CompactSpace (JoinStage G L) :=
  isCompact_iff_compactSpace.1 (IsClosed.isCompact <| isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_subtype_val.comp
      (Cone.continuous_height.comp (continuous_apply i))) continuous_const)

variable [CompactSpace G] [T2Space G] [Group G] [IsTopologicalGroup G]

instance : ContinuousSMul G (JoinStage G L) where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (g := fun p : G × Cone G => Cone.map (p.1 * ·) p.2)
      (continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.mul (continuous_snd.comp continuous_snd))))).comp
      (continuous_fst.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G] in
/-- A tuple continued by the vertex is eventually zero and keeps its sum. -/
theorem extend_mem (x : JoinStage G L) :
    let y := fun i : ℕ => if h : i < L + 1 then x.1 ⟨i, h⟩ else Cone.mk 0 1
    (∃ N, ∀ i ≥ N, Cone.height (y i) = 0) ∧ ∑ᶠ i, (Cone.height (y i) : ℝ) = 1 := by
  refine ⟨⟨L + 1, fun i hi => by simp [Nat.not_lt.2 hi]⟩, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (L + 1)) fun i hi => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by simp [h]), Finset.sum_range]
  simpa [Fin.is_le] using x.2

/-- A stage inside Milnor's universal space. -/
def toUniversal (x : JoinStage G L) : UniversalSpace G :=
  ⟨fun i => if h : i < L + 1 then x.1 ⟨i, h⟩ else Cone.mk 0 1, x.extend_mem⟩

omit [IsTopologicalGroup G] in
theorem toUniversal_smul (g : G) (x : JoinStage G L) :
    toUniversal (g • x) = g • toUniversal x := by
  refine Subtype.ext (funext fun i => ?_)
  rw [UniversalSpace.smul_coe]
  simp only [toUniversal]
  split_ifs with h
  · rfl
  · rw [Cone.map_mk]
    exact Cone.mk_zero _ _

omit [IsTopologicalGroup G] in
theorem continuous_toUniversal : Continuous (toUniversal : JoinStage G L → UniversalSpace G) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases h : i < L + 1
  · simp only [dif_pos h]
    exact (continuous_apply (⟨i, h⟩ : Fin (L + 1))).comp continuous_subtype_val
  · simpa only [dif_neg h] using continuous_const

end JoinStage

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) (L : ℕ)

namespace ThomDatum

/-- The matrix of a group element times the root of the height, on the cone. -/
def coneMatrix : Cone D.K → Matrix ι ι ℝ :=
  Quotient.lift (fun a => Real.sqrt (a.1 : ℝ) • (D.ρ a.2 : Matrix ι ι ℝ)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp [ha, hb]

theorem coneMatrix_mul (g : D.K) (c : Cone D.K) :
    D.coneMatrix (Cone.map (g * ·) c) = (D.ρ g : Matrix ι ι ℝ) * D.coneMatrix c := by
  induction c using Quotient.inductionOn with
  | _ a => simp [coneMatrix, Cone.map, Quotient.map_mk]

theorem continuous_coneMatrix : Continuous D.coneMatrix :=
  ((Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).smul
    ((continuous_subtype_val.comp D.continuous_ρ).comp continuous_snd)).quotient_lift _

/-- The rows of the frame over a stage, one block of coordinates for each copy of the group. -/
def stageFrame (x : JoinStage D.K L) (j : ι) : Fin (L + 1) × ι → ℝ :=
  fun c => D.coneMatrix (x.1 c.1) j c.2

theorem stageFrame_orthonormal (x : JoinStage D.K L) (a b : ι) :
    ∑ c, D.stageFrame L x a c * D.stageFrame L x b c = if a = b then 1 else 0 := by
  have h : ∀ c : Cone D.K, ∑ k, D.coneMatrix c a k * D.coneMatrix c b k =
      (Cone.height c : ℝ) * if a = b then 1 else 0 := fun c => by
    induction c using Quotient.inductionOn with
    | _ t =>
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff ι ℝ).1 (D.ρ t.2).2) a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Real.sqrt (t.1 : ℝ) * _ * (Real.sqrt (t.1 : ℝ) * _) = (t.1 : ℝ) * _
      rw [mul_mul_mul_comm, Real.mul_self_sqrt t.1.2.1]
  simp only [Fintype.sum_prod_type, stageFrame, h, ← Finset.sum_mul, x.2, one_mul]

theorem stageFrame_smul (g : D.K) (x : JoinStage D.K L) (j : ι) (c : Fin (L + 1) × ι) :
    D.stageFrame L (g • x) j c = ∑ k, (D.ρ g : Matrix ι ι ℝ) j k * D.stageFrame L x k c := by
  simp only [stageFrame, JoinStage.smul_coe, coneMatrix_mul, Matrix.mul_apply]

theorem continuous_stageFrame (j : ι) (c : Fin (L + 1) × ι) :
    Continuous fun x : JoinStage D.K L => D.stageFrame L x j c :=
  (D.continuous_coneMatrix.comp ((continuous_apply c.1).comp continuous_subtype_val)).matrix_elem
    j c.2

/-- The coordinates of the frame over the stage `L`. -/
abbrev StageVector (ι : Type) (L : ℕ) := Fin (L + 1) × ι → ℝ

/-- A point of a stage with a vector orthogonal to its frame or the point at infinity. -/
abbrev StagePoint :=
  {p : JoinStage D.K L × OnePoint (StageVector ι L) //
    ∀ w : StageVector ι L, p.2 = (w : OnePoint (StageVector ι L)) →
      ∀ j, ∑ c, D.stageFrame L p.1 j c * w c = 0}

instance : MulAction D.K (D.StagePoint L) where
  smul g p := ⟨(g • p.1.1, p.1.2), fun w hw j => by
    simp only [stageFrame_smul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, p.2 w hw]⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ _) rfl)
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul _ _ _) rfl)

/-- Points with infinite vector are identified, as are points in one orbit of `N`. -/
def stageSetoid : Setoid (D.StagePoint L) where
  r a b := a.1.2 = ∞ ∧ b.1.2 = ∞ ∨ ∃ g ∈ D.N, g • a = b
  iseqv :=
    { refl := fun a => Or.inr ⟨1, one_mem _, one_smul _ _⟩
      symm := by
        rintro a b (h | ⟨g, hg, rfl⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨g⁻¹, inv_mem hg, inv_smul_smul g a⟩
      trans := by
        rintro a b c (⟨ha, hb⟩ | ⟨g, hg, rfl⟩) (⟨hb', hc⟩ | ⟨h, hh, rfl⟩)
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inl ⟨hb', hc⟩
        · exact Or.inr ⟨h * g, mul_mem hh hg, mul_smul h g a⟩ }

/-- The Thom space of the complement of the frame over the orbits of a stage. -/
abbrev StageThom : TopCat.{0} := TopCat.of (Quotient (D.stageSetoid L))

/-- Its base point. -/
def stageBase : D.StageThom L :=
  Quotient.mk _ ⟨(JoinStage.point, ∞), fun w hw => absurd hw.symm (coe_ne_infty w)⟩

/-- The part of the next stage over the points whose last height is zero. -/
def stageBottom : Set (D.StageThom (L + 1)) :=
  Quotient.mk _ '' {a | a.1.2 = ∞ ∨ Cone.height (a.1.1.1 (Fin.last (L + 1))) = 0}

instance : CompactSpace (D.StagePoint L) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have e : ({p | ∀ w : StageVector ι L, p.2 = (w : OnePoint (StageVector ι L)) →
      ∀ j, ∑ c, D.stageFrame L p.1 j c * w c = 0} :
        Set (JoinStage D.K L × OnePoint (StageVector ι L))) =
      ((fun a : JoinStage D.K L × StageVector ι L => (a.1, (a.2 : OnePoint _))) ''
        {a | ∃ j, ∑ c, D.stageFrame L a.1 j c * a.2 c ≠ 0})ᶜ := by
    ext ⟨x, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists, Prod.mk.injEq,
      not_exists, not_and]
    refine ⟨fun h y w ⟨j, hj⟩ hy hw => ?_, fun h w hw j => ?_⟩
    · subst hy
      exact hj (h w hw.symm j)
    · by_contra hj
      exact h x w ⟨j, hj⟩ rfl hw.symm
  refine (congrArg IsClosed e).mpr ?_
  refine ((Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).isOpenMap _
    ?_).isClosed_compl
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun j => isOpen_ne_fun
    (continuous_finsetSum _ fun c _ =>
      ((D.continuous_stageFrame L j c).comp continuous_fst).mul
        ((continuous_apply c).comp continuous_snd)) continuous_const

end ThomDatum

end StableHomotopy

end Canon

end
