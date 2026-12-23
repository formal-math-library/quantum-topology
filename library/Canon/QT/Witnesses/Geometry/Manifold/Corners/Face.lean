import Canon.Geometry.Manifold.Corners.Face
import Canon.Geometry.Manifold.Corners.Face.Sanity

open Set Topology Manifold Bundle
open scoped ContDiff
open FaceSanity FaceSanity.Framed

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Corners.Face

/-- The datum of length `1`: the framed point over each `x ∈ X₁ = ℝ`, mapped to `x ∈ X₀ = ℝ`. -/
abbrev D : SingularityDatum 1 1 := diagDatum ℝ

/-- The half-open interval `M = [0, 1)`. -/
abbrev HO : Type := Ico (0 : ℝ) 1

/-- The stratum `M₁`, of dimension `1 - dim ℝ⁰ - 1 = 0`. -/
abbrev S0 : Type := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ Cod - 1))

instance : Subsingleton S0 := ⟨fun a b => by ext i; have := i.2; simp at this⟩

/-- The stratum `ℝ^(1 - dim ((ℝ⁰ ⊕ ℝ) ⊕ T M₁))` of the recoded fibre. -/
abbrev PtS3 : Type := Str 1 ((Cod × ℝ) × S0)

instance : Subsingleton PtS3 :=
  ⟨fun a b => by ext i; have := i.2; simp [Module.finrank_prod] at this⟩

/-- The boundary point `0 ∈ [0, 1)`. -/
abbrev o : HO := ⟨0, left_mem_Ico.2 zero_lt_one⟩

/-- The inclusion `ι : M₁ → M` of the stratum `{0}`. -/
def bdι (_ : S0) : HO := o

/-- The map `q : M₁ → X₁ = ℝ`. -/
def bdq (_ : S0) : ℝ := 0

/-- The link `q*E = E₁ ×_{X₁} M₁` (a point). -/
abbrev L : Type := {z : D.E × S0 // D.p z.1 = bdq z.2}

/-- The point of the link. -/
def lpt : L := ⟨(⟨0, ()⟩, 0), rfl⟩

instance : Unique L where
  default := lpt
  uniq z := by
    obtain ⟨⟨⟨b, u⟩, s⟩, h⟩ := z
    have hb : b = 0 := h
    subst hb
    exact Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))

/-- The regular part `M - M₁ = (0, 1)`. -/
abbrev Reg : Type := ↥(range bdι)ᶜ

theorem mem_range_bdι (x : HO) : x ∈ range bdι ↔ (x : ℝ) = 0 :=
  ⟨fun ⟨_, h⟩ => by rw [← h]; rfl, fun h => ⟨0, Subtype.ext h.symm⟩⟩

/-- `(0, 1) ≅ M - M₁`, `t ↦ 1 - t` (the cone coordinate). -/
def flip : Ioo (0 : ℝ) 1 ≃ₜ Reg where
  toFun t := ⟨⟨1 - t, by constructor <;> linarith [t.2.1, t.2.2]⟩, by
    rw [mem_compl_iff, mem_range_bdι]; show 1 - (t : ℝ) ≠ 0; linarith [t.2.2]⟩
  invFun x := ⟨1 - x.1.1, by
    have h0 : (x.1 : ℝ) ≠ 0 := fun h => x.2 ((mem_range_bdι _).2 h)
    have := x.1.2
    constructor
    · linarith [this.2]
    · have := lt_of_le_of_ne this.1 (Ne.symm h0); linarith⟩
  left_inv t := Subtype.ext (by simp)
  right_inv x := Subtype.ext (Subtype.ext (by simp))
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2
    (continuous_const.sub continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.2 (continuous_const.sub
    (continuous_subtype_val.comp continuous_subtype_val : Continuous fun x : Reg => (x.1.1 : ℝ)))

/-- The stratum chart of `link × (0, 1)`: `ℝ ≅ pt × (0, 1)`, `z ↦ (pt, u₀ (ell z))`. -/
def hτ : LineS ≃ₜ L × ↥(Ioo (0 : ℝ) 1) :=
  ell.toHomeomorph.trans (U₀.trans (Homeomorph.uniqueProd L _).symm)

/-- The stratum chart of the regular part: `ℝ ≅ (0, 1)`, `z ↦ 1 - u₀ (ell z)`. -/
def hReg : LineS ≃ₜ Reg := ell.toHomeomorph.trans (U₀.trans flip)

/-- The cone `f : (0, 1] × q*E → M`, `f(t, e) = 1 - t`. -/
def cone (w : ↥(Ioc (0 : ℝ) 1) × L) : HO :=
  ⟨1 - w.1, by constructor <;> linarith [w.1.2.1, w.1.2.2]⟩

theorem cone_notMem (t : ↥(Ioc (0 : ℝ) 1)) (z : L) (ht : t.1 < 1) : cone (t, z) ∉ range bdι := by
  rw [mem_range_bdι]; show 1 - (t : ℝ) ≠ 0; linarith

/-- `T ⊕ ((ℝ⁰ ⊕ ℝ) ⊕ T M₁) ≃ ℝ`, `(a, ((w, r), s)) ↦ r`. -/
def ptLin3 : (PtS3 × ((Cod × ℝ) × S0)) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.snd ℝ Cod ℝ).comp (ContinuousLinearMap.fst ℝ (Cod × ℝ) S0)).comp
      (ContinuousLinearMap.snd ℝ PtS3 ((Cod × ℝ) × S0)))
    ((ContinuousLinearMap.inr ℝ PtS3 ((Cod × ℝ) × S0)).comp
      ((ContinuousLinearMap.inl ℝ (Cod × ℝ) S0).comp (ContinuousLinearMap.inr ℝ Cod ℝ)))
    (fun _ => Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _)))
    (fun _ => rfl)

/-- The link `q*E`: the positively framed point, mapped to `0 ∈ X₀`. -/
abbrev linkStr : (trivDatum ℝ 1).Structure (Cod × ℝ) L :=
  framedStructureOn (fun _ => lpt) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => 0) continuous_const
    (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The fibre `p⁻¹(0)` recoded to codimension `(ℝ⁰ ⊕ ℝ) ⊕ T M₁`. -/
abbrev sigStr : (trivDatum ℝ 1).Structure ((Cod × ℝ) × S0)
    ↥((TotalSpace.proj : DiagE ℝ → ℝ) ⁻¹' {0}) :=
  framedStructureOn (fun _ => fibPt ℝ 0) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => 0) continuous_const
    (fun _ => frame ptLin3 1 one_ne_zero)
    ((frame ptLin3 1 one_ne_zero).continuous.comp continuous_snd)

/-- The fibre `p⁻¹(0)` times the open `U = T₀ M₁` (a point). -/
abbrev tauStr : (trivDatum ℝ 1).Structure (Cod × ℝ)
    (↥((TotalSpace.proj : DiagE ℝ → ℝ) ⁻¹' {0}) × ↥(univ : Set S0)) :=
  framedStructureOn (fun _ => (fibPt ℝ 0, ⟨0, mem_univ _⟩)) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => 0) continuous_const
    (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The regular part `(0, 1)`, framed by the velocity of the cone coordinate. -/
abbrev regStr : (trivDatum ℝ 1).Structure Cod Reg :=
  framedStructureOn hReg hReg.isClosedEmbedding hReg.surjective (fun _ => 0) continuous_const
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

/-- The product of the link with `(0, 1)`. -/
abbrev prodStr : (trivDatum ℝ 1).Structure Cod (L × ↥(Ioo (0 : ℝ) 1)) :=
  framedStructureOn hτ hτ.isClosedEmbedding hτ.surjective (fun _ => 0) continuous_const
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

instance : IsEmpty ↥(range linkStr.ι)ᶜ := ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩

instance : IsEmpty ↥(range tauStr.ι)ᶜ := ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩

instance : IsEmpty ↥(range prodStr.ι)ᶜ := ⟨fun x => x.2 (hτ.surjective x.1)⟩

instance : IsEmpty ↥(range regStr.ι)ᶜ := ⟨fun x => x.2 (hReg.surjective x.1)⟩

theorem cone_hτ (y : LineS) :
    (⟨cone (⟨(hτ y).2.1, Ioo_subset_Ioc_self (hτ y).2.2⟩, (hτ y).1),
      cone_notMem _ _ (hτ y).2.2.2⟩ : Reg) = hReg y := rfl

theorem isProd_cone : (trivDatum ℝ 1).IsProd (Ioo (0 : ℝ) 1) linkStr prodStr := by
  refine ⟨hCol₀, contMDiff_fst_hCol₀, ?_, fun _ => rfl, fun y v w => ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2
      ((contDiff_const.add (contDiff_θ.comp contDiff_G₀)).comp ell.contDiff)
  · show (⟨(0 : ℝ), _⟩ : TotalSpace (Fib 1) (trivDatum ℝ 1).ζ) = ⟨(0 : ℝ), _⟩
    congr 1
    exact frame_pt_eq _ _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * 1) (mfderiv_u₀ y v)).trans (by ring))
  · exact ⟨⟨⟨⟨fun x => x.1.2 ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩, trivial,
      fun x => absurd ⟨0, Subsingleton.elim _ _⟩ x.1.2, IsOpenEmbedding.of_isEmpty _⟩

theorem isEmb_cone : (trivDatum ℝ 1).IsEmb (ContinuousLinearEquiv.refl ℝ Cod) prodStr regStr
    fun w => ⟨cone (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), cone_notMem _ _ w.2.2.2⟩ := by
  refine ⟨?_, id, IsOpenEmbedding.id, contMDiff_id, cone_hτ, fun y v w => ?_,
    fun x hx => absurd (hτ.surjective x) hx, IsOpenEmbedding.of_isEmpty _⟩
  · have e : (fun w : L × ↥(Ioo (0 : ℝ) 1) =>
        (⟨cone (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), cone_notMem _ _ w.2.2.2⟩ : Reg)) =
        hReg ∘ hτ.symm := by
      funext w
      conv_lhs => rw [← hτ.apply_symm_apply w]
      exact cone_hτ _
    rw [e]
    exact hReg.isOpenEmbedding.comp hτ.symm.isOpenEmbedding
  · show (⟨(0 : ℝ), _⟩ : TotalSpace (Fib 1) (trivDatum ℝ 1).ζ) = ⟨(0 : ℝ), _⟩
    rw [mfderiv_id]
    rfl

instance : IsEmpty ↥(range (fibStr ℝ 0).ι)ᶜ := ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩

instance : IsEmpty ↥(range sigStr.ι)ᶜ := ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩

/-- The fibre `p⁻¹(0)`, recoded along any `Λ` keeping the normal coordinate, is `sigStr`. -/
theorem isEmb_fiber (Λ : (Z1 ℝ 0 × ℝ) ≃L[ℝ] ((Cod × ℝ) × S0)) (hΛ : ∀ w, (Λ w).1.2 = w.2) :
    (trivDatum ℝ 1).IsEmb Λ (fibStr ℝ 0) sigStr id := by
  refine ⟨IsOpenEmbedding.id, fun _ => (0 : PtS3), isOpenEmbedding_of_subsingleton _,
    contMDiff_const, fun _ => Subsingleton.elim _ _, fun y v w => ?_,
    fun x hx => absurd ⟨0, Subsingleton.elim _ _⟩ hx, IsOpenEmbedding.of_isEmpty _⟩
  show (⟨(0 : ℝ), _⟩ : TotalSpace (Fib 1) (trivDatum ℝ 1).ζ) = ⟨(0 : ℝ), _⟩
  congr 1
  exact congrArg (fun r => fibEquiv.symm (r * 1)) (hΛ w)

/-- `tauStr` is the product of `sigStr` with `U = T₀ M₁` (a point), sliced at `0`. -/
theorem isSlice_fiber : (trivDatum ℝ 1).IsSlice (univ : Set S0) ⟨0, mem_univ _⟩ sigStr tauStr := by
  refine ⟨homeoPt 0 (0, ⟨0, mem_univ _⟩), ?_, contMDiff_const, fun _ => Subsingleton.elim _ _,
    fun _ _ _ _ => rfl, ⟨⟨⟨⟨fun x => isEmptyElim x.1⟩⟩⟩, trivial, fun x => isEmptyElim x.1,
      IsOpenEmbedding.of_isEmpty _⟩⟩
  exact contMDiff_const

/-- `p⁻¹(0) × U → q*E`, `(e, u) ↦ (e, y)`, is an open embedding of framed points. -/
theorem isEmb_link (y : S0) : (trivDatum ℝ 1).IsEmb (ContinuousLinearEquiv.refl ℝ (Cod × ℝ))
    tauStr linkStr (fun w : ↥((TotalSpace.proj : DiagE ℝ → ℝ) ⁻¹' {0}) × ↥(univ : Set S0) =>
      (⟨(w.1.1, y), w.1.2⟩ : L)) :=
  ⟨isOpenEmbedding_of_subsingleton _, fun _ => 0, isOpenEmbedding_of_subsingleton _,
    contMDiff_const, fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl,
    fun _ hx => absurd ⟨0, Subsingleton.elim _ _⟩ hx, IsOpenEmbedding.of_isEmpty _⟩

/-- The half-open interval `[0, 1)` as a framed `1`-manifold with boundary over the length-`1`
datum `diagDatum ℝ`: stratum `{0}` with link the framed point, cone `f(t, e) = 1 - t`, regular
part `(0, 1)` framed by `d(1 - u₀ ∘ ell)`. -/
def halfOpenStr : SingularityDatum.Step.Structure D Cod HO where
  S := S0
  ι := bdι
  isClosedEmbedding := by
    refine ⟨.of_subsingleton _, ?_⟩
    · have : range bdι = {x : HO | (x : ℝ) = 0} := Set.ext mem_range_bdι
      rw [this]
      exact isClosed_eq continuous_subtype_val continuous_const
  q := bdq
  continuous_q := continuous_const
  tangentEquiv _ := (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    (S0 × Cod) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 - 1)))
  continuous_tangentEquiv := continuous_of_const fun _ _ =>
    congrArg (TotalSpace.mk (0 : ℝ))
      (Subsingleton.elim (α := EuclideanSpace ℝ (Fin (1 - 1))) _ _)
  link := linkStr
  link_fiber y := ⟨univ, ⟨0, mem_univ _⟩, fun w => ⟨(w.1.1, y), w.1.2⟩, sigStr, tauStr,
    fun _ => y, isOpen_univ, fun _ => rfl, rfl, isOpenEmbedding_of_subsingleton _,
    contMDiffOn_const, ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := S0) _ _,
    fun _ _ => rfl, isEmb_fiber _ fun _ => rfl, isSlice_fiber, isEmb_link y⟩
  regular := regStr
  cone := cone
  cone_one z := Subtype.ext (sub_self (1 : ℝ))
  cone_notMem := cone_notMem
  isOpenEmbedding_cone := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
    · have := (Homeomorph.subLeft (1 : ℝ)).isEmbedding.comp
        (IsEmbedding.subtypeVal.comp (Homeomorph.prodUnique ↥(Ioo (0 : ℝ) 1) L).isEmbedding)
      exact this
    · have : range (fun w : ↥(Ioo (0 : ℝ) 1) × L =>
          cone (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)) = {x : HO | 0 < (x : ℝ)} := by
        ext x
        constructor
        · rintro ⟨w, rfl⟩
          show 0 < 1 - (w.1 : ℝ)
          linarith [w.1.2.2]
        · intro hx
          refine ⟨(⟨1 - x, by linarith [x.2.2], by linarith [show 0 < (x : ℝ) from hx]⟩, lpt),
            Subtype.ext ?_⟩
          show 1 - (1 - (x : ℝ)) = x
          ring
      rw [this]
      exact isOpen_Ioi.preimage continuous_subtype_val
  isOpen_range := by
    convert isOpen_univ
    exact eq_univ_of_forall fun x => ⟨.inl (⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩,
      lpt), Subtype.ext (by show 1 - (1 - (x : ℝ)) = x; ring)⟩
  isQuotientMap := by
    refine isQuotientMap_of_rightInverse (Continuous.rangeFactorization
      (continuous_sum_dom.2 ⟨?_, ?_⟩))
      (r := fun x => .inl (⟨1 - x.1, by linarith [x.1.2.2], by linarith [x.1.2.1]⟩, lpt)) ?_ ?_
    · exact continuous_induced_rng.2 (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))
    · exact continuous_const
    · refine continuous_inl.comp (Continuous.prodMk ?_ continuous_const)
      exact continuous_induced_rng.2 (continuous_const.sub
        ((continuous_subtype_val.comp continuous_subtype_val :
          Continuous fun x : ↥(range (Sum.elim cone bdι)) => (x.1 : ℝ))))
    · intro x
      exact Subtype.ext (Subtype.ext (by show 1 - (1 - (x.1 : ℝ)) = x.1; ring))
  range_subset_cone _ x hx := ⟨(⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩, lpt),
    Subtype.ext (by show 1 - (1 - (x : ℝ)) = x; ring)⟩
  isEmb_cone := ⟨prodStr, isProd_cone, isEmb_cone⟩

theorem nonempty_structure_halfOpen : Nonempty (SingularityDatum.Step.Structure D Cod HO) :=
  ⟨halfOpenStr⟩

/-- The stratum and the link are nonempty, the regular part is the open interval. -/
theorem halfOpenStr_nondegenerate : Nonempty halfOpenStr.S ∧
    Nonempty {z : D.E × halfOpenStr.S // D.p z.1 = halfOpenStr.q z.2} ∧
    range halfOpenStr.ι = {o} :=
  ⟨⟨(0 : S0)⟩, ⟨lpt⟩, Set.ext fun x => by
    rw [mem_singleton_iff]; exact (mem_range_bdι x).trans ⟨fun h => Subtype.ext h,
      fun h => h ▸ rfl⟩⟩

/-- Inhabitant (Remark 4.3.15, `n = 1`): the stage holding the `1`-dimensional singularity data of
length `0`, i.e. pairs `(X₀, ζ₀)` (Example 4.3.8), with their `(X₀, ζ₀)`-manifold structures;
the framed datum `X₀ = pt`, `ζ₀ = ℝ¹` is among its data. -/
def framedStage : SingularityDatum.Stage := SingularityDatum.stage 1 1

/-- Over `framedStage`, the framed datum carries the framed open interval `(-1, 1)`. -/
theorem framedStage_structure_nonempty :
    ∃ d : framedStage.Datum, Nonempty (framedStage.Structure d Cod Int') :=
  ⟨framedDatum 1, ⟨intStr⟩⟩

/-- Inhabitant (Example 4.3.22's boundary datum, framed, `n = 1`): the singularity datum of length
`1` with `X₀ = X₁ = pt`, `ζ₀ = ℝ¹`, `ζ₁ = ℝ⁰` and `E₁ → X₁` the positively framed point, whose
`X⃗`-manifolds are framed `1`-manifolds with boundary. -/
def boundaryDatum : SingularityDatum.Step 1 1 (SingularityDatum.stage 1 1) := diagDatum PUnit

/-- The total space `E₁` of `boundaryDatum` is nonempty (its fibre is the framed point). -/
theorem boundaryDatum_E_nonempty : Nonempty boundaryDatum.E := ⟨⟨PUnit.unit, ()⟩⟩

/-- Inhabitant: the half-open interval `(0, 1]` as an `X⃗`-manifold of codimension `ℝ⁰` over
`boundaryDatum`: stratum `{1}`, link the framed point, regular part `(0, 1)`. -/
def halfOpenX : SingularityDatum.Step.XManifold boundaryDatum Cod :=
  ⟨↥(Ioc (0 : ℝ) 1), FaceSanity.Framed.halfOpen⟩

/-- The stratum of `halfOpenX` is nonempty. -/
theorem halfOpenX_stratum_nonempty : Nonempty halfOpenX.str.S := ⟨(0 : Tn)⟩

end QT.Witnesses.Geometry.Manifold.Corners.Face
