/-
A link in a ball beside a coloured link multiplies its skein by a bracket.
-/
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator

/-!
# Coloured links in a ball

A coloured link inside an embedded copy of space, beside a coloured link outside the closure of
that copy, has the skein of the outside link times the bracket of the inside link in space.

## Main results

* `Canon.SkeinModule.threadEach_union_ball`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Polynomial

namespace Canon.SkeinModule

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {R : Type*} [CommRing R] [Nontrivial R]
  {A : Rˣ}

/-- **A link in a ball beside a link outside it.** -/
theorem threadEach_union_ball {f : EuclideanSpace ℝ (Fin 3) → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving (standardOrientation 3) o f)
    (C : FramedLink (𝓡 3) M) (hC : Disjoint C.image (closure (range f)))
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hd : Disjoint (K.map hf hinj ho.injective_mfderiv).image C.image)
    (P : Fin K.numComponents → R[X]) (Q : Fin C.numComponents → R[X]) :
    threadEach o A ((K.map hf hinj ho.injective_mfderiv).union C hd) (Fin.append P Q) =
      Skein.SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A K P) •
        threadEach o A C Q := by
  let U : TopologicalSpace.Opens M := ⟨(closure (range f))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨C₀, hC₀⟩ := C.exists_map_subtypeVal_eq U fun p hp => hC.notMem_of_mem_left hp
  have hUo := o.isOrientationPreserving_restrict U
  have hfg : Disjoint (range f) (range (Subtype.val : U → M)) := by
    rw [disjoint_left]
    rintro p hp ⟨u, rfl⟩
    exact u.2 (subset_closure hp)
  obtain rfl := (hC₀ Subtype.val_injective hUo.injective_mfderiv).symm
  set e₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := FramedLink.emptyLink _ _
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  set b := Skein.SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A K P)
  have hk : threadEach (standardOrientation 3) A K P =
      b • threadEach (standardOrientation 3) A e₀ fun _ => Polynomial.X := by
    refine sub_eq_zero.1 (Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero ?_)
    rw [threadEach_X, map_sub, map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul,
      mul_one, sub_self]
  have hd₀ : Disjoint (e₀.map hf hinj ho.injective_mfderiv).image
      (C₀.map contMDiff_subtype_val Subtype.val_injective hUo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hfg.mono (image_subset_range _ _) (image_subset_range _ _)
  rw [threadEach_union_map K C₀ P Q hf hinj ho contMDiff_subtype_val Subtype.val_injective hUo
    hfg hd, hk, map_smul, LinearMap.smul_apply,
    ← threadEach_union_map e₀ C₀ (fun _ => Polynomial.X) Q hf hinj ho contMDiff_subtype_val
      Subtype.val_injective hUo hfg hd₀]
  congr 1
  refine Eq.trans ?_ (threadEach_of_band_eq (R := R) (o := o) (A := A)
    (K := C₀.map contMDiff_subtype_val Subtype.val_injective hUo.injective_mfderiv)
    (K' := (e₀.map hf hinj ho.injective_mfderiv).union (C₀.map contMDiff_subtype_val
      Subtype.val_injective hUo.injective_mfderiv) hd₀)
    (finCongr (zero_add _).symm) (fun _ => false) (fun c t => ?_) Q)
  · refine congrArg _ (_root_.funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      erw [Fin.append_right]
      exact congrArg Q (Fin.ext (zero_add _).symm)
  · show Fin.append (e₀.map hf hinj ho.injective_mfderiv).band
      (C₀.map contMDiff_subtype_val Subtype.val_injective hUo.injective_mfderiv).band _ t = _
    refine Eq.trans (congrFun (congrArg (Fin.append (e₀.map hf hinj ho.injective_mfderiv).band
      (C₀.map contMDiff_subtype_val Subtype.val_injective hUo.injective_mfderiv).band)
        (?_ : _ = Fin.natAdd _ c)) t) ?_
    · exact Fin.ext (zero_add _).symm
    · rw [Fin.append_right]

end Canon.SkeinModule

end
