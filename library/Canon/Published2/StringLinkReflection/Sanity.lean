/-
Tests for the mirror images of string links.
-/
import Canon.Published2.StringLinkReflection
import Canon.Lemmas.Clasper.PureBraidInverse
import Canon.Lemmas.Clasper.VerticalStringLinkLink
import Canon.Lemmas.Knot.DiscStringLink.TwoStrings

/-!
# Tests for the mirror images of string links

* The strands of the mirror image are the reflected strands, and the mirror image of the mirror
  image is the string link itself.
* The mirror image of a composition is the composition of the mirror images in the opposite order,
  and equivalent string links have equivalent mirror images.
* For string links in vertical position both definitions agree.
* The mirror image of a pure braid is its inverse in the monoid of string links.
* Two strands that run once around each other are not isotopic to their mirror image.
-/

namespace Published2.StringLink.Sanity

open scoped Manifold ContDiff
open Set
open unitInterval (symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

section General

variable {x : Fin n → S} {γ γ' γ'' : Clasper.StringLink I x}

/-- Property. The mirror image of the mirror image is the string link itself. -/
theorem reflect_reflect : reflect (reflect γ) = γ :=
  Clasper.Link.ext (fun i t => Prod.ext (by simp [reflect]) (by simp [reflect])) fun j => j.elim0

/-- Property. A strand of the mirror image is the reflected strand. -/
theorem range_reflect_arc (i : Fin n) : range ((reflect γ).arc i) =
    (fun p : S × unitInterval => (p.1, symm p.2)) '' range (γ.arc i) := by
  rw [← range_comp]
  exact unitInterval.symm_bijective.surjective.range_comp
    fun t => ((γ.arc i t).1, symm (γ.arc i t).2)

/-- Property. The mirror image exchanges the two factors of a composition. -/
theorem isComposition_reflect (h : Clasper.IsComposition γ γ' γ'') :
    Clasper.IsComposition (reflect γ') (reflect γ) (reflect γ'') := by
  intro i
  have h1 (p : S × unitInterval) : ((Clasper.lowerHalf p).1, symm (Clasper.lowerHalf p).2) =
      Clasper.upperHalf (p.1, symm p.2) :=
    Prod.ext rfl (Subtype.ext (by simp [Clasper.lowerHalf, Clasper.upperHalf]; ring))
  have h2 (p : S × unitInterval) : ((Clasper.upperHalf p).1, symm (Clasper.upperHalf p).2) =
      Clasper.lowerHalf (p.1, symm p.2) :=
    Prod.ext rfl (Subtype.ext (by simp [Clasper.lowerHalf, Clasper.upperHalf]; ring))
  rw [range_reflect_arc, range_reflect_arc, range_reflect_arc, h i, image_union, image_image,
    image_image, image_image, image_image, union_comm]
  simp only [h1, h2]

/-- A diffeomorphism of the unit interval that fixes `0` fixes `1`. -/
theorem apply_one_of_apply_zero (φ : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval) (h : φ 0 = 0) :
    φ 1 = 1 := by
  have hm : StrictMono φ := φ.continuous.strictMono_of_inj_boundedOrder
    ((congrArg (· ≤ φ ⊤) h).mpr bot_le) φ.injective
  obtain ⟨s, hs⟩ := φ.surjective 1
  exact top_le_iff.1 (hs.ge.trans (hm.monotone (le_top : s ≤ ⊤)))

/-- Property. Equivalent string links have equivalent mirror images. -/
theorem equivalent_reflect (h : Clasper.Link.Equivalent γ γ') :
    Clasper.Link.Equivalent (reflect γ) (reflect γ') := by
  obtain ⟨ψ, hψ, h0, hP, ha, -⟩ := h
  let e : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval :=
    ⟨unitInterval.symmHomeomorph.toEquiv, unitInterval.contMDiff_symm, unitInterval.contMDiff_symm⟩
  let F : (S × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (S × unitInterval) :=
    (Diffeomorph.refl I S ∞).prodCongr e
  have hF (p : S × unitInterval) : F (F p) = p := Prod.ext rfl (unitInterval.symm_symm p.2)
  refine ⟨fun t => (F.trans (ψ t)).trans F, F.contMDiff.comp
    (hψ.comp (contMDiff_fst.prodMk (F.contMDiff.comp contMDiff_snd))), ?_, fun t p => ?_,
    fun i => ?_, fun j => j.elim0⟩
  · ext1 p
    change F (ψ 0 (F p)) = p
    rw [h0]
    exact hF p
  · have hp : F (x p.1, if p.2 then 1 else 0) = (x p.1, if !p.2 then 1 else 0) := by
      refine Prod.ext rfl ?_
      change symm (if p.2 then 1 else 0) = _
      cases p.2 <;> simp
    change F (ψ t (F (x p.1, if p.2 then 1 else 0))) = _
    rw [hp]
    exact (congrArg F ((hP t (p.1, !p.2)).trans hp.symm)).trans (hF _)
  · obtain ⟨φ, hφ, h⟩ := ha i
    refine ⟨(e.trans φ).trans e, ?_, fun t => ?_⟩
    · change symm (φ (symm 0)) = 0
      rw [unitInterval.symm_zero, apply_one_of_apply_zero φ hφ, unitInterval.symm_one]
    · change F (γ'.arc i (symm t)) = F (ψ 1 (F (F (γ.arc i (symm (symm (φ (symm t))))))))
      rw [hF, unitInterval.symm_symm, h]

end General

section Vertical

variable {x : Fin n ↪ I.interior S} {γ γ' : Clasper.VerticalStringLink I x}

/-- Comparison. For string links in vertical position both definitions agree. -/
theorem toStringLink_reflectVertical [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S] :
    (reflectVertical γ).toStringLink = reflect γ.toStringLink :=
  Clasper.Link.ext (fun _ _ => Prod.ext rfl (unitInterval.symm_projIcc _).symm) fun j => j.elim0

/-- Value. The trivial string link is its own mirror image. -/
theorem reflectVertical_trivial :
    reflectVertical (Clasper.VerticalStringLink.trivial x) = .trivial x :=
  Clasper.VerticalStringLink.ext (fun _ _ => rfl) fun _ t => sub_sub_cancel 1 t

/-- Property. Isotopic string links have isotopic mirror images. -/
theorem isotopic_reflectVertical (h : γ.Isotopic γ') :
    (reflectVertical γ).Isotopic (reflectVertical γ') := by
  obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, rfl, rfl⟩ := h
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  refine ⟨fun s => reflectVertical (Γ s), ⟨⟨ε, hε, fun s i t ht => ?_⟩,
    fun i => (hs i).comp hr.contMDiff, fun i => contDiff_const.sub ((hh i).comp hr)⟩, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := hc s i (1 - t) (ht.symm.imp (by intro; linarith) (by intro; linarith))
  exact ⟨h1, (congrArg (1 - ·) h2).trans (sub_sub_cancel 1 t)⟩

/-- Example. The mirror image of a pure braid is its inverse. -/
theorem mk_mul_mk_reflectVertical (h : γ.IsPureBraid) :
    Clasper.StringLinkClass.mk γ * .mk (reflectVertical γ) = 1 := by
  obtain ⟨β, hγβ, hβ⟩ := h.exists_isotopic_height_eq
  obtain ⟨β', hβ', hs, h'⟩ := β.exists_isotopic_stack_trivial hβ
  have e : β' = reflectVertical β := Clasper.VerticalStringLink.ext hs fun i t => by
    rw [hβ']
    exact ((congrArg (1 - ·) (hβ i (1 - t))).trans (sub_sub_cancel 1 t)).symm
  rw [Clasper.StringLinkClass.mk_eq_mk hγβ,
    Clasper.StringLinkClass.mk_eq_mk (isotopic_reflectVertical hγβ), ← e]
  exact Clasper.StringLinkClass.mk_eq_mk h'

end Vertical

/-- Non-example. Two strands that run once around each other are not isotopic to their mirror
image. -/
theorem not_isotopic_reflectVertical_twist :
    ¬ Clasper.VerticalStringLink.Isotopic DiscStringLink.twist
      (reflectVertical DiscStringLink.twist) := by
  intro h
  have h1 : DiscStringLink.twist.IsPureBraid := fun i t => by
    change 0 < deriv (fun t : ℝ => t) t
    rw [deriv_id'']
    exact one_pos
  have h2 := Clasper.StringLinkClass.mk_eq_mk_iff.1 (mk_mul_mk_reflectVertical h1)
  have h3 : DiscStringLink.HomotopyClass.mk DiscStringLink.twist =
      .mk (reflectVertical DiscStringLink.twist) :=
    Quotient.sound (DiscStringLink.setoid_of_isotopic h)
  have h4 : DiscStringLink.HomotopyClass.mk DiscStringLink.twist ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h3]
    exact Quotient.sound (DiscStringLink.setoid_of_isotopic h2)
  have := DiscStringLink.mk_twist_pow_injective (a₁ := 2) (a₂ := 0) (h4.trans (pow_zero _).symm)
  norm_num at this

end Published2.StringLink.Sanity
