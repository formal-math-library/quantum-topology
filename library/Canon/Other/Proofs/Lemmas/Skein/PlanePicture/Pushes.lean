import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.States
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket

/-!
# Moving pictures of space rigidly

A vertical translation and a half turn about the first axis move pictures of the vertical plane to
pictures, the latter turning the framing over, which is undone by reversing it. The bracket of a
framed link depends only on its set of framed points, so it is a function of that set, unchanged
by these moves and by the end of any ambient isotopy.

## Main definitions

* `Canon.Skein.PlanePicture.flipPoint`: the half turn about the first axis with framing restored;
* `Canon.Skein.PlanePicture.setBracket`: the bracket of the link with a given set of framed
  points.

## Main results

* `Canon.Skein.PlanePicture.exists_isIsotopic_flip`;
* `Canon.Skein.PlanePicture.setBracket_push`.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.Skein.PlanePicture

open FrameParity
open SpaceBracket (push moved support_moved isIsotopic_moved)

lemma push_push_eq {φ ψ φ' ψ' : AmbientIsotopy}
    (h : ψ.toFun 1 ∘ φ.toFun 1 = ψ'.toFun 1 ∘ φ'.toFun 1) (p : TangentBundle (𝓡 3) E3) :
    push ψ (push φ p) = push ψ' (push φ' p) := by
  have hd : ∀ χ : AmbientIsotopy, MDifferentiable (𝓡 3) (𝓡 3) (χ.toFun 1) := fun χ =>
    (χ.contDiff_toFun 1).contMDiff.mdifferentiable (by simp)
  show (tangentMap (𝓡 3) (𝓡 3) (ψ.toFun 1) ∘ tangentMap (𝓡 3) (𝓡 3) (φ.toFun 1)) p =
    (tangentMap (𝓡 3) (𝓡 3) (ψ'.toFun 1) ∘ tangentMap (𝓡 3) (𝓡 3) (φ'.toFun 1)) p
  rw [← tangentMap_comp (hd ψ) (hd φ), ← tangentMap_comp (hd ψ') (hd φ'), h]

lemma push_push_eq_self {φ ψ : AmbientIsotopy} (h : ψ.toFun 1 ∘ φ.toFun 1 = id)
    (p : TangentBundle (𝓡 3) E3) : push ψ (push φ p) = p := by
  have hd : ∀ χ : AmbientIsotopy, MDifferentiable (𝓡 3) (𝓡 3) (χ.toFun 1) := fun χ =>
    (χ.contDiff_toFun 1).contMDiff.mdifferentiable (by simp)
  show (tangentMap (𝓡 3) (𝓡 3) (ψ.toFun 1) ∘ tangentMap (𝓡 3) (𝓡 3) (φ.toFun 1)) p = p
  rw [← tangentMap_comp (hd ψ) (hd φ), h, tangentMap_id]
  rfl

lemma push_symm_push (φ : AmbientIsotopy) (p : TangentBundle (𝓡 3) E3) :
    push φ.symm (push φ p) = p :=
  push_push_eq_self (φ := φ) (ψ := φ.symm) (funext (φ.left_inv 1)) p

/-- A framed point with its framing reversed. -/
def negPoint (p : TangentBundle (𝓡 3) E3) : TangentBundle (𝓡 3) E3 := ⟨p.proj, -p.2⟩

lemma push_negPoint (φ : AmbientIsotopy) (p : TangentBundle (𝓡 3) E3) :
    push φ (negPoint p) = negPoint (push φ p) := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (φ.toFun 1) p.proj (-p.2) : E3) =
    -(mfderiv (𝓡 3) (𝓡 3) (φ.toFun 1) p.proj p.2 : E3)
  exact map_neg _ _

lemma negPoint_negPoint (p : TangentBundle (𝓡 3) E3) : negPoint (negPoint p) = p :=
  TotalSpace.ext rfl (heq_of_eq (neg_neg _))

/-- The upward vertical vector of length `a`. -/
def upward (a : ℝ) : E3 := EuclideanSpace.single 2 a

/-- A vertical translation of space. -/
def lifting (a : ℝ) : AmbientIsotopy := AmbientIsotopy.translation (upward a)

lemma lifting_toFun_one (a : ℝ) (x : E3) : (lifting a).toFun 1 x = x + upward a := by
  show x + (1 : ℝ) • upward a = _
  rw [one_smul]

lemma push_lifting (a : ℝ) (p : TangentBundle (𝓡 3) E3) :
    push (lifting a) p = ⟨p.proj + upward a, p.2⟩ := by
  refine TotalSpace.ext (lifting_toFun_one a _) (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((lifting a).toFun 1) p.proj p.2 : E3) = p.2
  rw [show (lifting a).toFun 1 = fun x => x + upward a from funext (lifting_toFun_one a),
    mfderiv_eq_fderiv, fderiv_add_const]
  simp
  rfl

lemma push_lifting_framedPoint (a : ℝ) (w : ℂ) :
    push (lifting a) (framedPoint w) = framedPoint (w + a * Complex.I) := by
  rw [push_lifting]
  refine TotalSpace.ext ?_ HEq.rfl
  ext k
  fin_cases k <;> simp [spacePoint, upward]

/-- The half turn of space about the first axis. -/
def flipping : AmbientIsotopy := AmbientIsotopy.twist 0 (fun _ => Real.pi) contDiff_const

lemma flipping_toFun_one (x : E3) : flipping.toFun 1 x = !₂[x 0, -x 1, -x 2] := by
  show twistMap 0 (fun _ => Real.pi) 1 x = _
  ext k
  fin_cases k <;> simp [twistMap, rotateFirstAxis]

/-- The half turn about the first axis, with the framing turned back. -/
def flipPoint (p : TangentBundle (𝓡 3) E3) : TangentBundle (𝓡 3) E3 := negPoint (push flipping p)

lemma flipping_involutive : flipping.toFun 1 ∘ flipping.toFun 1 = id := funext fun x => by
  rw [comp_apply, flipping_toFun_one, flipping_toFun_one]
  ext k
  fin_cases k <;> simp

lemma flipPoint_flipPoint (p : TangentBundle (𝓡 3) E3) : flipPoint (flipPoint p) = p := by
  rw [flipPoint, flipPoint, push_negPoint, negPoint_negPoint,
    push_push_eq_self flipping_involutive]

lemma proj_flipPoint (p : TangentBundle (𝓡 3) E3) :
    (flipPoint p).proj = !₂[p.proj 0, -p.proj 1, -p.proj 2] :=
  flipping_toFun_one p.proj

lemma flipPoint_framedPoint (w : ℂ) : flipPoint (framedPoint w) = framedPoint (conj w) := by
  refine TotalSpace.ext ?_ (heq_of_eq ?_)
  · refine (proj_flipPoint _).trans ?_
    ext k
    fin_cases k <;> simp [spacePoint]
  show -(mfderiv (𝓡 3) (𝓡 3) (flipping.toFun 1) (spacePoint w) normal : E3) = normal
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => spacePoint w + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add (spacePoint w)
  have h2 := ((flipping.contDiff_toFun 1).differentiable (by simp)
    (spacePoint w + (0 : ℝ) • normal)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => flipping.toFun 1 (spacePoint w + t • normal)) =
      fun t => flipping.toFun 1 (spacePoint w) + t • -normal := by
    funext t
    rw [flipping_toFun_one, flipping_toFun_one]
    ext k
    fin_cases k <;> simp [spacePoint, normal]
  have h4 : HasDerivAt (fun t : ℝ => flipping.toFun 1 (spacePoint w) + t • -normal) (-normal) 0 :=
      by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-normal)).const_add
      (flipping.toFun 1 (spacePoint w))
  rw [zero_smul, add_zero] at h2
  rw [comp_def, h3] at h2
  exact (congrArg Neg.neg (h2.unique h4)).trans (neg_neg _)

/-- A link turned about the first axis, its framing turned back, is isotopic to it. -/
theorem exists_isIsotopic_flip (L : FramedLink (𝓡 3) E3) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = flipPoint '' L.support ∧ L.IsIsotopic L' := by
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_neg (moved flipping L)
  refine ⟨L', ?_, (isIsotopic_moved flipping L).trans _ _ _ hiso⟩
  rw [hL', support_moved, image_image]
  rfl

variable {R : Type*} [CommRing R] (A : Rˣ)

open scoped Classical in
/-- The bracket of the link with the given framed points, zero if there is none. -/
def setBracket (S : Set (TangentBundle (𝓡 3) E3)) : R :=
  if h : ∃ L : FramedLink (𝓡 3) E3, L.support = S then
    SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A h.choose) else 0

lemma setBracket_eq {S : Set (TangentBundle (𝓡 3) E3)} {L : FramedLink (𝓡 3) E3}
    (h : L.support = S) :
    setBracket A S = SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) :=
        by
  have hS : ∃ L : FramedLink (𝓡 3) E3, L.support = S := ⟨L, h⟩
  rw [setBracket, dif_pos hS, SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (hS.choose_spec.trans h.symm))]

lemma setBracket_eq_of_isIsotopic {L L' : FramedLink (𝓡 3) E3} (h : L.IsIsotopic L') :
    setBracket A L.support = setBracket A L'.support := by
  rw [setBracket_eq A (L := L) rfl, setBracket_eq A (L := L') rfl,
    SkeinModule.mk_eq_mk_of_isIsotopic h]

/-- The end of an ambient isotopy keeps the bracket of a set of framed points. -/
theorem setBracket_push (φ : AmbientIsotopy) (S : Set (TangentBundle (𝓡 3) E3)) :
    setBracket A (push φ '' S) = setBracket A S := by
  by_cases hS : ∃ L : FramedLink (𝓡 3) E3, L.support = S
  · obtain ⟨L, rfl⟩ := hS
    rw [← support_moved, ← setBracket_eq_of_isIsotopic A (isIsotopic_moved φ L)]
  · have hS' : ¬ ∃ L : FramedLink (𝓡 3) E3, L.support = push φ '' S := fun ⟨L, hL⟩ =>
      hS ⟨moved φ.symm L, by
        rw [support_moved, hL, image_image]
        exact (image_congr fun p _ => push_symm_push φ p).trans (image_id' S)⟩
    rw [setBracket, setBracket, dif_neg hS, dif_neg hS']

end Canon.Skein.PlanePicture

end
