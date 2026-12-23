import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Skein.SkeinCategory

/-!
# Scaling the thickened surface onto a slab

The affine change of the height that sends the slab between the faces onto a slab between two
levels.

## Main definitions

* `Canon.SkeinDiagram.slabScale`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SkeinDiagram

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S] [ChartedSpace H S]

/-- The height `h` goes to `a + (b - a) h`. -/
def slabScale (a b : ℝ) (z : S × ℝ) : S × ℝ := (z.1, a + (b - a) * z.2)

variable {a b : ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A point goes into the slab exactly when it is between the faces. -/
lemma slabScale_snd_mem_Icc_iff (hab : a < b) (z : S × ℝ) :
    (slabScale a b z).2 ∈ Icc a b ↔ z.2 ∈ Icc (0 : ℝ) 1 := by
  simp only [slabScale, mem_Icc]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2, sub_pos.2 hab]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A point goes inside the slab exactly when it is strictly between the faces. -/
lemma slabScale_snd_mem_Ioo_iff (hab : a < b) (z : S × ℝ) :
    (slabScale a b z).2 ∈ Ioo a b ↔ z.2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [slabScale, mem_Ioo]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2, sub_pos.2 hab]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The scaling is injective. -/
lemma slabScale_injective (hab : a < b) : Injective (slabScale (S := S) a b) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :)
    (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel (congrArg Prod.snd h)))

/-- The scaling is smooth. -/
lemma contMDiff_slabScale :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (slabScale (S := S) a b) :=
  contMDiff_fst.prodMk
    ((show ContDiff ℝ ∞ fun h : ℝ => a + (b - a) * h by fun_prop).contMDiff.comp contMDiff_snd)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Scaling the slab to the cylinder undoes the scaling into it. -/
lemma slabScale_leftInverse (hab : a < b) (z : S × ℝ) :
    ((slabScale a b z).1, ((slabScale a b z).2 - a) / (b - a)) = z :=
  Prod.ext rfl (by simp [slabScale, sub_ne_zero.2 hab.ne'])

/-- The scaling of the slab to the cylinder is smooth. -/
lemma contMDiff_slabUnscale :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ fun z : S × ℝ => (z.1, (z.2 - a) / (b - a)) :=
  contMDiff_fst.prodMk
    ((show ContDiff ℝ ∞ fun h : ℝ => (h - a) / (b - a) by fun_prop).contMDiff.comp contMDiff_snd)

/-- The differential of the scaling. -/
lemma mfderiv_slabScale (z : S × ℝ) (v : E × ℝ) :
    (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) z v : E × ℝ) =
      (v.1, (b - a) * v.2) := by
  have hf : HasDerivAt (fun h : ℝ => a + (b - a) * h) (b - a) z.2 := by
    simpa using ((hasDerivAt_id z.2).const_mul (b - a)).const_add a
  have h := (hasMFDerivAt_id (I := I) z.1).prodMap hf.hasFDerivAt.hasMFDerivAt
  have hd := h.mfderiv
  rw [(hasMFDerivAt_id (I := I) z.1).mfderiv, hf.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  refine (DFunLike.congr_fun hd v).trans (Prod.ext rfl ?_)
  show (v.2 : ℝ) • (b - a) = (b - a) * v.2
  rw [smul_eq_mul, mul_comm]

/-- The scaled framed point. -/
lemma tangentMap_slabScale (d : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale (S := S) a b) d =
      ⟨slabScale a b d.proj, ((d.2 : E × ℝ).1, (b - a) * (d.2 : E × ℝ).2)⟩ :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (mfderiv_slabScale d.proj d.2))

end Canon.SkeinDiagram

end
