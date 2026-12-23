/-
Proofs of the Birman exact sequence.
-/
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Surface.BoundaryCompact
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.BirmanExactSequence.Statements

/-!
# The Birman exact sequence: proofs

Pushes are ends of isotopies through `Surface.homeoGroup o ∅` from the identity.  Every interior
loop is a track of such an isotopy, and isotopies with homotopic tracks have ends isotopic
fixing the marked point, which gives the homomorphism; concatenating isotopies gives the
product.  An end is isotopic to the identity fixing the point only if the track is central in
`π₁(S, x)`, whose centre is trivial for negative Euler characteristic.
-/

open scoped Manifold ContDiff unitInterval
open Set

noncomputable section

namespace Surface.BirmanExactSequence

open Homeomorph (fixing IsotopicThrough)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S}

/-- The class of a loop given by a family is pushed to the class of the end of the family. -/
theorem isPush_mk {F : I → S ≃ₜ S} (hF : Continuous fun p : I × S => F p.1 p.2)
    (hfix : ∀ t, F t ∈ fixing ((𝓡∂ 2).boundary S)) (hF0 : F 0 = 1) {q : Path x x}
    (hq : ∀ t, q t = F t x) (h₁ : F 1 ∈ homeoGroup o {x}) :
    HomeoMod.IsPush o x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
      (QuotientGroup.mk ⟨F 1, h₁⟩) :=
  ⟨F, hF, hfix, hF0, h₁, q, hq, rfl, rfl⟩

/-- A push along a product is the product of pushes: the family of the second factor is followed
by that of the first. -/
theorem IsPush.mul {γ δ : FundamentalGroup S x} {φ ψ : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ φ) (h' : HomeoMod.IsPush o x δ ψ) :
    HomeoMod.IsPush o x (γ * δ) (φ * ψ) := by
  obtain ⟨F, hF, hfix, hF0, hF1, q, hq, rfl, rfl⟩ := h
  obtain ⟨G, hG, hgix, hG0, hG1, r, hr, rfl, rfl⟩ := h'
  let a : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  let b : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ))
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  have ha0 : ∀ s : I, (s : ℝ) ≤ 1 / 2 → a s = 0 := fun s hs =>
    projIcc_of_le_left zero_le_one (by linarith)
  have hb1 : ∀ s : I, 1 / 2 ≤ (s : ℝ) → b s = 1 := fun s hs =>
    projIcc_of_right_le zero_le_one (by linarith)
  have e0 : a 0 = 0 ∧ b 0 = 0 := ⟨ha0 0 (by norm_num), by simp [b]⟩
  have e1 : a 1 = 1 ∧ b 1 = 1 := ⟨by norm_num [a], hb1 1 (by norm_num)⟩
  refine ⟨fun s => F (a s) * G (b s),
    hF.comp ((ha.comp continuous_fst).prodMk
      (hG.comp ((hb.comp continuous_fst).prodMk continuous_snd))),
    fun s => mul_mem (hfix _) (hgix _), ?_, ?_, r.trans q, fun s => ?_, ?_,
    (FundamentalGroup.fromPath_mk_trans _ _).symm⟩
  · simp only [e0.1, e0.2, hF0, hG0, mul_one]
  · simp only [e1.1, e1.2]
    exact mul_mem hF1 hG1
  · change r.trans q s = F (a s) (G (b s) x)
    rw [Path.trans_apply]
    split_ifs with hs
    · rw [ha0 s hs, hF0, hr]
      refine congrArg (fun t => G t x) ?_
      exact (projIcc_of_mem zero_le_one _).symm
    · have hs' : 1 / 2 ≤ (s : ℝ) := (not_le.1 hs).le
      rw [hb1 s hs', ← hr, r.target, hq]
      refine congrArg (fun t => F t x) ?_
      exact (projIcc_of_mem zero_le_one _).symm
  · exact congrArg QuotientGroup.mk (Subtype.ext (by simp only [e1.1, e1.2]; rfl))

/-- A class whose push is trivial is central. -/
theorem mem_center_of_isPush_one {γ : FundamentalGroup S x}
    (h : HomeoMod.IsPush o x γ 1) : γ ∈ Subgroup.center (FundamentalGroup S x) := by
  obtain ⟨F, hF, -, hF0, h₁, q, hq, h1, rfl⟩ := h
  have h2 : IsotopicThrough (homeoGroup o {x}) (F 1) 1 :=
    Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 h1)
  rw [← homeoGroup_inf_fixing x] at h2
  exact fromPath_mem_center_of_isotopicThrough_one hF hF0 hq h2

variable [T2Space S]

/-- The end of an isotopy fixing the boundary that returns `x` is in the group of `(S, x)`. -/
theorem end_mem {F : I → S ≃ₜ S} (hF : Continuous fun p : I × S => F p.1 p.2)
    (hfix : ∀ t, F t ∈ fixing ((𝓡∂ 2).boundary S)) (hF0 : F 0 = 1) (h1 : F 1 x = x) :
    F 1 ∈ homeoGroup o {x} :=
  (homeoGroup_inf_fixing (o := o) x).le (Homeomorph.mem_inf_fixing_singleton.2
    ⟨mem_homeoGroup_of_isotopy hF hF0 hfix 1, h1⟩)

/-- An interior path is the track of an isotopy fixing the boundary. -/
theorem exists_family (o : Manifold.Orientation (𝓡∂ 2) S) {α : Path x x}
    (hα : ∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) :
    ∃ F : I → S ≃ₜ S, Continuous (fun p : I × S => F p.1 p.2) ∧
      (∀ t, F t ∈ fixing ((𝓡∂ 2).boundary S)) ∧ F 0 = 1 ∧ ∀ t, F t x = α t := by
  obtain ⟨L, hL, -, hLG, hL0, hLx⟩ := exists_tracking o α.continuous hα
  exact ⟨L, hL, fun t => (hLG t).1.2, hL0, fun t => by rw [← hLx t, α.source]⟩

/-- Every class has exactly one push. -/
theorem existsUnique_isPush (hx : (𝓡∂ 2).IsInteriorPoint x) (γ : FundamentalGroup S x) :
    ∃! φ, HomeoMod.IsPush o x γ φ := by
  obtain ⟨α, hα, rfl⟩ := exists_interior_loop hx γ
  obtain ⟨F, hF, hfix, hF0, hFx⟩ := exists_family o hα
  have h1 : F 1 x = x := (hFx 1).trans α.target
  refine ⟨_, isPush_mk hF hfix hF0 (fun t => (hFx t).symm) (end_mem hF hfix hF0 h1), ?_⟩
  rintro φ ⟨F', hF', hfix', hF0', hF1', q, hq, rfl, hclass⟩
  rw [HomeoMod.mk_eq_mk_iff]
  show IsotopicThrough (homeoGroup o {x}) (F' 1) (F 1)
  rw [← homeoGroup_inf_fixing x]
  exact isotopicThrough_fixing_of_homotopic_tracks (diffeoGroup_le_homeoGroup ∅)
    (fun f hf _ hy => isInteriorPoint_of_mem_fixing_boundary hf.2.1 hy) hx
    hF' (mem_homeoGroup_of_isotopy hF' hF0' hfix') hF0'
    hF (mem_homeoGroup_of_isotopy hF hF0 hfix) hF0 hq (fun t => (hFx t).symm)
    (FundamentalGroup.fromPath_mk_eq_iff.1 hclass)

/-- Point pushing. -/
theorem exists_push (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ push : FundamentalGroup S x →* HomeoMod o {x},
      ∀ γ φ, HomeoMod.IsPush o x γ φ ↔ φ = push γ := by
  choose p hp hu using existsUnique_isPush (o := o) hx
  exact ⟨MonoidHom.mk' p fun γ δ => (hu _ _ (IsPush.mul (hp γ) (hp δ))).symm,
    fun γ φ => ⟨hu γ φ, fun h => h ▸ hp γ⟩⟩

variable (o) {g b n : ℕ}

omit [T2Space S] in
/-- Proof of `Surface.BirmanExactSequence.exists_pushHom`.

Route: the interior is included by a homotopy equivalence as the boundary is compact
(`Manifold.exists_homotopyEquiv_interior_of_isCompact_boundary`,
`Manifold.exists_path_interior_homotopic`); an interior loop is the track of an isotopy fixing the
boundary (`Surface.exists_tracking`); isotopies keep the orientation
(`Surface.mem_homeoGroup_of_isotopy`); following one isotopy by another gives the product
(`Surface.BirmanExactSequence.IsPush.mul`). Departure: in the published proof of the exact sequence,
which the source only quotes, the class is well defined by the fibre bundle `Homeo(S) → S` and its
exact sequence of homotopy groups. In its place isotopies with homotopic tracks have ends isotopic
fixing the point (`Surface.isotopicThrough_fixing_of_homotopic_tracks`). -/
theorem exists_pushHom_proved (hS : IsOfType S g b n) (_hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (∃ e : ContinuousMap.HomotopyEquiv {y : S // (𝓡∂ 2).IsInteriorPoint y} S,
        ∀ y, e.toFun y = y.1) ∧
      (∀ γ : FundamentalGroup S x, ∃ α : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = γ) ∧
      (∀ α α' : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) →
        (∀ t, (𝓡∂ 2).IsInteriorPoint (α' t)) → α.Homotopic α' →
        ∃ K : α.Homotopy α', ∀ p, (𝓡∂ 2).IsInteriorPoint (K p)) ∧
      (∀ α β : Path x x,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.trans α))) ∧
      (∀ α : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) →
        (∃ F : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => F p.1 p.2) ∧
            (∀ t, ∀ y ∈ (𝓡∂ 2).boundary S, F t y = y) ∧ F 0 = 1 ∧
            ∀ t, F t x = α t) ∧
          ∀ F : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => F p.1 p.2) →
            (∀ t, ∀ y ∈ (𝓡∂ 2).boundary S, F t y = y) → F 0 = 1 →
            (∀ t, F t x = α t) → F 1 ∈ homeoGroup o {x}) ∧
      ∃ push : FundamentalGroup S x →* HomeoMod o {x},
        ∀ γ φ, HomeoMod.IsPush o x γ φ ↔ φ = push γ := by
  have := hS.t2Space
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior_of_isCompact_boundary
    (J := 𝓡∂ 2) (F := S) (hS.isCompact_boundary _ (by simp))
  refine ⟨⟨e, he⟩, exists_interior_loop hx, fun α α' hα hα' h => ?_,
    fun α β => (FundamentalGroup.fromPath_mk_trans β α).symm, fun α hα => ?_, exists_push hx⟩
  · obtain ⟨P, P', hP, hP', ⟨K⟩⟩ := Manifold.exists_path_interior_homotopic hx hα hα' h
    exact ⟨(K.map ⟨Subtype.val, continuous_subtype_val⟩).cast (Path.ext (funext hP))
      (Path.ext (funext hP')), fun p => (K p).2⟩
  · exact ⟨exists_family o hα,
      fun F hF hfix hF0 hFx => end_mem hF hfix hF0 ((hFx 1).trans α.target)⟩

omit [T2Space S] in
/-- Proof of `Surface.BirmanExactSequence.forget_surjective`.

Route: a homeomorphism is isotopic, through homeomorphisms fixing the boundary, to one that fixes
the interior point (`Surface.exists_fixing_isotopicThrough`), by moving the image of the point back
along an interior path, in place of the end of the long exact sequence of the fibre bundle `Homeo(S)
→ S` of the published proof. -/
theorem forget_surjective_proved (hS : IsOfType S g b n) (_hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (∀ (f : homeoGroup o {x}) (hf : (f : S ≃ₜ S) ∈ homeoGroup o ∅),
        HomeoMod.forget o {x} (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, hf⟩) ∧
      Function.Surjective (HomeoMod.forget o {x}) := by
  have := hS.t2Space
  have := hS.pathConnectedSpace
  refine ⟨fun f _ => HomeoMod.forget_mk f, fun φ => ?_⟩
  obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨g, hg, hfg⟩ := exists_fixing_isotopicThrough (diffeoGroup_le_homeoGroup ∅)
    (fun f hf _ hy => isInteriorPoint_of_mem_fixing_boundary hf.2.1 hy) hx hf
  exact ⟨QuotientGroup.mk ⟨g, (homeoGroup_inf_fixing (o := o) x).le hg⟩,
    (HomeoMod.forget_mk _).trans (HomeoMod.mk_eq_mk_iff.2 hfg.symm)⟩

omit [T2Space S] in
/-- Proof of `Surface.BirmanExactSequence.ker_forget_eq_range_push`.

Route: an isotopy from the identity to a homeomorphism fixing the point has a loop as its track, so
its end is the push of that loop (`Surface.exists_track_of_isotopicThrough_one`,
`Surface.BirmanExactSequence.exists_push`), and conversely the isotopy of a push shows that
forgetting kills it. Departure: the published proof takes both from the long exact sequence of
homotopy groups of the fibre bundle `Homeo(S) → S`, the evaluation at the point. In its place stand
`Surface.exists_tracking` (an interior path is the track of an isotopy) and
`Surface.isotopicThrough_fixing_of_homotopic_tracks` (isotopies with homotopic tracks have isotopic
ends), both within `Surface.BirmanExactSequence.exists_push`. -/
theorem ker_forget_eq_range_push_proved (hS : IsOfType S g b n) (_hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ push : FundamentalGroup S x →* HomeoMod o {x},
      (∀ γ φ, HomeoMod.IsPush o x γ φ ↔ φ = push γ) ∧
        (HomeoMod.forget o {x}).ker = push.range := by
  have := hS.t2Space
  obtain ⟨push, hpush⟩ := exists_push (o := o) hx
  refine ⟨push, hpush, le_antisymm (fun φ hφ => ?_) ?_⟩
  · obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective φ
    rw [MonoidHom.mem_ker, HomeoMod.forget_mk] at hφ
    have hf1 : IsotopicThrough (homeoGroup o ∅) f 1 :=
      Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 hφ)
    obtain ⟨F, hF, hFG, hF0, rfl, q, hq⟩ := exists_track_of_isotopicThrough_one hf1
      (((homeoGroup_inf_fixing (o := o) x).ge hf).2 x rfl)
    exact ⟨_, ((hpush _ _).1 (isPush_mk hF (fun t => (hFG t).2.1) hF0 hq hf)).symm⟩
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨F, hF, hfix, hF0, h₁, q, -, hφ, -⟩ := (hpush γ (push γ)).2 rfl
    rw [MonoidHom.mem_ker, ← hφ, HomeoMod.forget_mk]
    refine (QuotientGroup.eq_one_iff _).2 (Homeomorph.mem_isotopicToOne.2 ?_)
    have := (Homeomorph.isotopicThrough_of_family hF
      (mem_homeoGroup_of_isotopy (o := o) hF hF0 hfix)).symm
    rwa [hF0] at this

omit [T2Space S] in
/-- Proof of `Surface.BirmanExactSequence.push_injective`.

Route: the source refers to Birman and to Farb and Margalit, *A primer on mapping class groups*,
Theorem 4.6. The push of a loop exists and is multiplicative by
`Surface.BirmanExactSequence.exists_push`. A loop whose push is trivial is central in the
fundamental group (`Surface.BirmanExactSequence.mem_center_of_isPush_one`, by
`Surface.fromPath_mem_center_of_isotopicThrough_one`), and the centre is trivial for negative Euler
characteristic (`Surface.IsOfType.center_fundamentalGroup_eq_bot`). Departure: the book reads
injectivity off the long exact sequence of the fibre bundle `Homeo(S) → S`, as the identity
component of `Homeo(S)` is contractible; the two facts on the centre replace this. -/
theorem push_injective_proved (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ push : (FundamentalGroup S x)ᵐᵒᵖ →* HomeoMod o {x},
      (∀ γ φ, HomeoMod.IsPush o x γ⁻¹ φ ↔ φ = push (MulOpposite.op γ)) ∧
        Function.Injective push ∧
          ∀ α : Path x x, push (MulOpposite.op
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))) = 1 →
            α.Homotopic (Path.refl x) := by
  have := hS.t2Space
  obtain ⟨push, hpush⟩ := exists_push (o := o) hx
  have hinj : Function.Injective push := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro γ hγ
    rw [← hS.center_fundamentalGroup_eq_bot hχ x]
    exact mem_center_of_isPush_one (o := o) ((hpush γ 1).2 hγ.symm)
  let push' : (FundamentalGroup S x)ᵐᵒᵖ →* HomeoMod o {x} :=
    push.comp (MulEquiv.inv' (FundamentalGroup S x)).symm.toMonoidHom
  have hinj' : Function.Injective push' := hinj.comp (MulEquiv.injective _)
  refine ⟨push', fun γ φ => hpush γ⁻¹ φ, hinj', fun α hα => ?_⟩
  have h1 : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) = 1 :=
    hinj' (hα.trans (map_one push').symm)
  exact FundamentalGroup.fromPath_mk_eq_iff.1 (MulOpposite.op_injective h1)

end Surface.BirmanExactSequence

end
