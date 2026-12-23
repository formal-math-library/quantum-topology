import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Separation
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The stated skein algebra of a disjoint union

If the surface is the disjoint union of two open parts, its stated skein algebra is the tensor
product of those of the parts: a tangle goes to the tensor product of the classes of its parts.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_pushOpensHom`: the map induced by a part;
* `Canon.Skein.StatedSkeinAlgebra.exists_tensorEquiv`: the isomorphism with the tensor product.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {U V : Opens F}

namespace StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

variable (o u) in
/-- An open part that reflects boundary edges induces a homomorphism of stated skein algebras. -/
theorem exists_pushOpensHom (hU : IsEdgeReflecting U) :
    ∃ f : StatedSkeinAlgebra (o.restrict U) u →ₐ[R] StatedSkeinAlgebra o u,
      ∀ α, f (mk (o.restrict U) u α) = mk o u (α.pushOpens hU) := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom (o := o.restrict U) (u := u)
    (fun α => mk o u (α.pushOpens hU))
    (fun α β h => mk_eq_of_isIsotopic (StatedTangle.IsIsotopic.pushOpens hU (.rel _ _ h)))
    (by rw [StatedTangle.pushOpens_empty, mk_empty])
    (fun α β => by rw [StatedTangle.pushOpens_stack, mk_mul_mk])
    (fun _ _ _ h => mk_kauffman (h.pushOpens hU)) (fun _ _ h => mk_trivialLoop (h.pushOpens hU))
    (fun _ _ h => mk_capExtension (h.pushOpens hU))
    (fun _ _ _ h => mk_capExtension_self (h.pushOpens hU))
    (fun _ _ _ h => mk_boundaryTriple (h.pushOpens hU))
  exact ⟨f, hf⟩

/-- A property of the stated skein algebra that is closed under linear combinations holds
everywhere when it holds for every tangle. -/
lemma induction_mk {P : StatedSkeinAlgebra o u → Prop} (x : StatedSkeinAlgebra o u)
    (h : ∀ α, P (mk o u α)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : R) x, P x → P (c • x)) : P x := by
  let q : TangleModule F R →ₐ[R] StatedSkeinAlgebra o u :=
    Ideal.Quotient.mkₐ R (relatorIdeal (isStackClosed_statedRelators o u))
  obtain ⟨y, rfl⟩ : ∃ y, q y = x := Ideal.Quotient.mk_surjective x
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, ← zero_smul R (mk o u (StatedTangle.empty F))]
    exact hsmul _ _ (h _)
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single γ r =>
    induction γ using Quotient.inductionOn with
    | h γ =>
      have e : MonoidAlgebra.single (TangleClass.mk γ) r = r • freeClass R γ := by simp [freeClass]
      show P (q (MonoidAlgebra.single (TangleClass.mk γ) r))
      rw [e, map_smul]
      exact hsmul _ _ (h γ)

/-- The class of the part of a tangle does not depend on the part. -/
lemma mk_eq_of_isOpensPart [T2Space F] {α : StatedTangle F} {A A' : StatedTangle U}
    (h : IsOpensPart α A) (h' : IsOpensPart α A') :
    mk (o.restrict U) u A = mk (o.restrict U) u A' :=
  mk_eq_of_isIsotopic (h.isIsotopic h')

/-- Parts with the same framed points and signed ends have one class. -/
lemma mk_eq_of_part_eq [T2Space F] {α : StatedTangle F} {A B : StatedTangle U}
    (hA : IsOpensPart α A) {K : Set (FramedPoint U)}
    {E : Set ((U × ℝ) × ℤˣ)} (h : A.support = K ∧ A.statedEnds = E)
    (h' : B.support = K ∧ B.statedEnds = E) :
    mk (o.restrict U) u A = mk (o.restrict U) u B :=
  mk_eq_of_isOpensPart hA ⟨(h'.1.trans h.1.symm).trans hA.1, (h'.2.trans h.2.symm).trans hA.2⟩

end StatedSkeinAlgebra

section Sides

variable (hUV : IsCompl (U : Set F) V)
include hUV

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma forall_notMem_right {X : Type*} {f : X → U} (x : X) : (f x : F) ∉ V :=
  hUV.disjoint.notMem_of_mem_left (f x).2

/-- A plane chart lies on one of two complementary sides and misses the other. -/
lemma IsPositivePlaneChart.side {f : EuclideanSpace ℝ (Fin 2) → F}
    (h : IsPositivePlaneChart o f) :
    (∃ f' : EuclideanSpace ℝ (Fin 2) → U, Subtype.val ∘ f' = f ∧
        IsPositivePlaneChart (o.restrict U) f' ∧ ∀ p, f p ∉ V) ∨
      ∃ f' : EuclideanSpace ℝ (Fin 2) → V, Subtype.val ∘ f' = f ∧
        IsPositivePlaneChart (o.restrict V) f' ∧ ∀ p, f p ∉ U := by
  rcases h.part (isClosed_of_isCompl hUV) with ⟨f', rfl, hf'⟩ | hm
  · exact .inl ⟨f', rfl, hf', fun p => forall_notMem_right hUV p⟩
  rcases h.part (isClosed_of_isCompl hUV.symm) with ⟨f', rfl, hf'⟩ | hm'
  · exact .inr ⟨f', rfl, hf', hm⟩
  · exact absurd (hUV.sup_eq_top.ge (mem_univ (f 0)) : f 0 ∈ (U : Set F) ∪ V)
      (not_or.2 ⟨hm 0, hm' 0⟩)

/-- A half plane chart lies on one of two complementary sides and misses the other. -/
lemma IsPositiveHalfPlaneChart.side {f : EuclideanHalfSpace 2 → F}
    (h : IsPositiveHalfPlaneChart o f) :
    (∃ f' : EuclideanHalfSpace 2 → U, Subtype.val ∘ f' = f ∧
        IsPositiveHalfPlaneChart (o.restrict U) f' ∧ ∀ p, f p ∉ V) ∨
      ∃ f' : EuclideanHalfSpace 2 → V, Subtype.val ∘ f' = f ∧
        IsPositiveHalfPlaneChart (o.restrict V) f' ∧ ∀ p, f p ∉ U := by
  rcases h.part (isClosed_of_isCompl hUV) with ⟨f', rfl, hf'⟩ | hm
  · exact .inl ⟨f', rfl, hf', fun p => forall_notMem_right hUV p⟩
  rcases h.part (isClosed_of_isCompl hUV.symm) with ⟨f', rfl, hf'⟩ | hm'
  · exact .inr ⟨f', rfl, hf', hm⟩
  · exact absurd
      (hUV.sup_eq_top.ge (mem_univ (f (halfPlanePoint 0))) :
        f (halfPlanePoint 0) ∈ (U : Set F) ∪ V)
      (not_or.2 ⟨hm _, hm' _⟩)

end Sides

namespace StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ} [T2Space F]

variable (o u) in
/-- The stated skein algebra of a disjoint union of two parts is the tensor product of those of
the parts: a tangle goes to the tensor product of the classes of its parts. -/
theorem exists_tensorEquiv (hUV : IsCompl (U : Set F) V) :
    ∃ e : StatedSkeinAlgebra o u ≃ₐ[R]
        StatedSkeinAlgebra (o.restrict U) u ⊗[R] StatedSkeinAlgebra (o.restrict V) u,
      ∀ (α : StatedTangle F) (A : StatedTangle U) (B : StatedTangle V),
        IsOpensPart α A → IsOpensPart α B →
          e (mk o u α) = mk (o.restrict U) u A ⊗ₜ mk (o.restrict V) u B := by
  set hU := isClosed_of_isCompl hUV
  set hV := isClosed_of_isCompl hUV.symm
  have sU := isEdgeReflecting_of_isClosed hU
  have sV := isEdgeReflecting_of_isClosed hV
  let a : StatedTangle F → StatedSkeinAlgebra (o.restrict U) u :=
    fun α => mk (o.restrict U) u (α.opensPart hU)
  let b : StatedTangle F → StatedSkeinAlgebra (o.restrict V) u :=
    fun α => mk (o.restrict V) u (α.opensPart hV)
  have pA := StatedTangle.isOpensPart_opensPart hU
  have pB := StatedTangle.isOpensPart_opensPart hV
  obtain ⟨ρ, hρ, -⟩ := existsUnique_algHom (o := o) (u := u)
    (fun α => a α ⊗ₜ[R] b α)
    (fun α β h => by
      simp only [a, b, mk_eq_of_isIsotopic (StatedTangle.IsIsotopic.opensPart hU (.rel _ _ h)),
        mk_eq_of_isIsotopic (StatedTangle.IsIsotopic.opensPart hV (.rel _ _ h))])
    (by
      rw [Algebra.TensorProduct.one_def]
      refine congrArg₂ (· ⊗ₜ[R] ·) ?_ ?_ <;> refine Eq.trans ?_ mk_empty
      · exact mk_eq_of_isOpensPart (pA _) (isOpensPart_empty fun z hz => by
          rw [(Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩] at hz; exact absurd hz (notMem_empty z))
      · exact mk_eq_of_isOpensPart (pB _) (isOpensPart_empty fun z hz => by
          rw [(Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩] at hz; exact absurd hz
              (notMem_empty z)))
    (fun α β => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mk_mul_mk, mk_mul_mk]
      exact congrArg₂ (· ⊗ₜ[R] ·) (mk_eq_of_isOpensPart (pA _) ((pA α).stack (pA β)))
        (mk_eq_of_isOpensPart (pB _) ((pB α).stack (pB β))))
    (fun α αA αB h => by
      obtain ⟨ψ, c, r, K, E, hψ, hc, h₀, h₁, h₂⟩ := h
      rcases hψ.side hUV with ⟨f, rfl, hf, hn⟩ | ⟨f, rfl, hf, hn⟩
      · have hb := fun {X : StatedTangle F} {S}
            (hX : AgreesInColumn ((Subtype.val ∘ f) ∘ planePoint) modelBox c r K E S ∅ X) =>
          mk_eq_of_part_eq (o := o) (u := u) (pB α) (B := X.opensPart _)
            (h₀.part_of_forall_notMem (fun p => hn _) (pB α))
            (hX.part_of_forall_notMem (fun p => hn _) (pB X))
        simp only [b, ← hb h₁, ← hb h₂]
        rw [show a α = _ from mk_kauffman ⟨f, c, r, _, _, hf, hc.part, h₀.part (pA α),
          h₁.part (pA αA), h₂.part (pA αB)⟩, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
      · have hb := fun {X : StatedTangle F} {S}
            (hX : AgreesInColumn ((Subtype.val ∘ f) ∘ planePoint) modelBox c r K E S ∅ X) =>
          mk_eq_of_part_eq (o := o) (u := u) (pA α) (B := X.opensPart _)
            (h₀.part_of_forall_notMem (fun p => hn _) (pA α))
            (hX.part_of_forall_notMem (fun p => hn _) (pA X))
        simp only [a, ← hb h₁, ← hb h₂]
        rw [show b α = _ from mk_kauffman ⟨f, c, r, _, _, hf, hc.part, h₀.part (pB α),
          h₁.part (pB αA), h₂.part (pB αB)⟩, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul])
    (fun γ α h => by
      obtain ⟨ψ, c, r, hψ, hc, h₀⟩ := h
      rcases hψ.side hUV with ⟨f, rfl, hf, hn⟩ | ⟨f, rfl, hf, hn⟩
      · rw [show b α = b γ from mk_eq_of_part_eq (pB α)
          (h₀.part_of_forall_notMem (fun p => hn _) (pB α)) ⟨(pB γ).1, (pB γ).2⟩]
        rw [show a α = _ from mk_trivialLoop (β := γ.opensPart hU) ⟨f, c, r, hf,
          (pA γ).1 ▸ hc.part, (pA γ).1 ▸ (pA γ).2 ▸ h₀.part (pA α)⟩, TensorProduct.smul_tmul']
      · rw [show a α = a γ from mk_eq_of_part_eq (pA α)
          (h₀.part_of_forall_notMem (fun p => hn _) (pA α)) ⟨(pA γ).1, (pA γ).2⟩]
        rw [show b α = _ from mk_trivialLoop (β := γ.opensPart hV) ⟨f, c, r, hf,
          (pB γ).1 ▸ hc.part, (pB γ).1 ▸ (pB γ).2 ▸ h₀.part (pB α)⟩, TensorProduct.tmul_smul])
    (fun γ α h => by
      obtain ⟨ψ, c, r, hψ, hc, hg, h₀⟩ := h
      rcases hψ.side hUV with ⟨f, rfl, hf, hn⟩ | ⟨f, rfl, hf, hn⟩
      · rw [show b α = b γ from mk_eq_of_part_eq (pB α)
          (h₀.part_of_forall_notMem (fun p => hn _) (pB α)) ⟨(pB γ).1, (pB γ).2⟩]
        rw [show a α = _ from mk_capExtension (β := γ.opensPart hU) ⟨f, c, r, hf,
          (pA γ).1 ▸ hc.part, (pA γ).1 ▸ hg.part,
          (pA γ).1 ▸ (pA γ).2 ▸ h₀.part (pA α)⟩, TensorProduct.smul_tmul']
      · rw [show a α = a γ from mk_eq_of_part_eq (pA α)
          (h₀.part_of_forall_notMem (fun p => hn _) (pA α)) ⟨(pA γ).1, (pA γ).2⟩]
        rw [show b α = _ from mk_capExtension (β := γ.opensPart hV) ⟨f, c, r, hf,
          (pB γ).1 ▸ hc.part, (pB γ).1 ▸ hg.part,
          (pB γ).1 ▸ (pB γ).2 ▸ h₀.part (pB α)⟩, TensorProduct.tmul_smul])
    (fun ε γ α h => by
      obtain ⟨ψ, c, r, hψ, hc, hg, h₀⟩ := h
      rcases hψ.side hUV with ⟨f, rfl, hf, -⟩ | ⟨f, rfl, hf, -⟩
      · rw [show a α = 0 from mk_capExtension_self (β := γ.opensPart hU) (ε := ε) ⟨f, c, r, hf,
          (pA γ).1 ▸ hc.part, (pA γ).1 ▸ hg.part, (pA γ).1 ▸ (pA γ).2 ▸ h₀.part (pA α)⟩,
          TensorProduct.zero_tmul]
      · rw [show b α = 0 from mk_capExtension_self (β := γ.opensPart hV) (ε := ε) ⟨f, c, r, hf,
          (pB γ).1 ▸ hc.part, (pB γ).1 ▸ hg.part, (pB γ).1 ▸ (pB γ).2 ▸ h₀.part (pB α)⟩,
          TensorProduct.tmul_zero])
    (fun α α' β h => by
      obtain ⟨ψ, c, r, K, E, hψ, hc, hg, h₀, h₁, h₂⟩ := h
      rcases hψ.side hUV with ⟨f, rfl, hf, hn⟩ | ⟨f, rfl, hf, hn⟩
      · have hb := fun {X : StatedTangle F} {S e}
            (hX : AgreesInColumn ((Subtype.val ∘ f) ∘ halfPlanePoint) halfBox c r K E S e X) =>
          mk_eq_of_part_eq (o := o) (u := u) (pB α) (B := X.opensPart _)
            (h₀.part_of_forall_notMem (fun p => hn _) (pB α))
            (hX.part_of_forall_notMem (fun p => hn _) (pB X))
        simp only [b, ← hb h₁, ← hb h₂]
        rw [show a α = _ from mk_boundaryTriple ⟨f, c, r, _, _, hf, hc.part, hg.part,
          h₀.part (pA α), h₁.part (pA α'), h₂.part (pA β)⟩, TensorProduct.add_tmul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      · have hb := fun {X : StatedTangle F} {S e}
            (hX : AgreesInColumn ((Subtype.val ∘ f) ∘ halfPlanePoint) halfBox c r K E S e X) =>
          mk_eq_of_part_eq (o := o) (u := u) (pA α) (B := X.opensPart _)
            (h₀.part_of_forall_notMem (fun p => hn _) (pA α))
            (hX.part_of_forall_notMem (fun p => hn _) (pA X))
        simp only [a, ← hb h₁, ← hb h₂]
        rw [show b α = _ from mk_boundaryTriple ⟨f, c, r, _, _, hf, hc.part, hg.part,
          h₀.part (pB α), h₁.part (pB α'), h₂.part (pB β)⟩, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.tmul_smul])
  have hρ' : ∀ (α : StatedTangle F) A B, IsOpensPart α A → IsOpensPart α B →
      ρ (mk o u α) = mk (o.restrict U) u A ⊗ₜ mk (o.restrict V) u B := fun α A B hA hB => by
    rw [hρ]
    exact congrArg₂ (· ⊗ₜ[R] ·) (mk_eq_of_isOpensPart (pA α) hA) (mk_eq_of_isOpensPart (pB α) hB)
  obtain ⟨iU, hiU⟩ := exists_pushOpensHom o u (R := R) sU
  obtain ⟨iV, hiV⟩ := exists_pushOpensHom o u (R := R) sV
  have hoff : ∀ (A : StatedTangle U), ∀ z ∈ (A.pushOpens sU).support, z.proj.1 ∉ V := fun A z hz =>
      by
    rw [Tangle.support_pushOpens sU] at hz
    obtain ⟨q, -, rfl⟩ := hz
    exact hUV.disjoint.notMem_of_mem_left q.proj.1.2
  have hoff' : ∀ (B : StatedTangle V), ∀ z ∈ (B.pushOpens sV).support, z.proj.1 ∉ U :=
    fun B z hz => by
    rw [Tangle.support_pushOpens sV] at hz
    obtain ⟨q, -, rfl⟩ := hz
    exact hUV.symm.disjoint.notMem_of_mem_left q.proj.1.2
  have hpair : ∀ (A : StatedTangle U) (B : StatedTangle V) X,
      IsOpensPart X A → IsOpensPart X B → iU (mk _ u A) * iV (mk _ u B) = mk o u X := by
    intro A B X hA hB
    rw [hiU, hiV, mk_mul_mk]
    exact mk_eq_of_isIsotopic (StatedTangle.isIsotopic_stack_pushOpens hUV hA hB)
  have hcomm : ∀ x y, Commute (iU x) (iV y) := by
    have key : ∀ A B, iV (mk _ u B) * iU (mk _ u A) = iU (mk _ u A) * iV (mk _ u B) := by
      intro A B
      set X := (B.pushOpens sV).stack (A.pushOpens sU)
      have hA : IsOpensPart X ((StatedTangle.empty U).stack A) :=
        (isOpensPart_empty (hoff' B)).stack (isOpensPart_pushOpens sU A)
      have hB : IsOpensPart X (B.stack (StatedTangle.empty V)) :=
        (isOpensPart_pushOpens sV B).stack (isOpensPart_empty (hoff A))
      rw [hiV, hiU, mk_mul_mk, ← hpair _ _ X hA hB, ← mk_mul_mk, ← mk_mul_mk, mk_empty, mk_empty,
        one_mul, mul_one, hiU, hiV]
    intro x y
    refine induction_mk (P := fun x => Commute (iU x) (iV y)) x (fun A => ?_)
      (fun x z hx hz => by rw [map_add]; exact hx.add_left hz)
      fun c x hx => by rw [map_smul]; exact hx.smul_left c
    exact induction_mk (P := fun y => Commute (iU (mk _ u A)) (iV y)) y
      (fun B => (key A B).symm) (fun y z hy hz => by rw [map_add]; exact hy.add_right hz)
      fun c y hy => by rw [map_smul]; exact hy.smul_right c
  refine ⟨AlgEquiv.ofAlgHom ρ (Algebra.TensorProduct.lift iU iV hcomm) ?_ ?_, hρ'⟩
  · refine Algebra.TensorProduct.ext (algHom_ext fun A => ?_) (algHom_ext fun B => ?_)
    · simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one, hiU, AlgHom.coe_id, id_eq]
      rw [hρ' _ A (.empty V) (isOpensPart_pushOpens sU A) (isOpensPart_empty (hoff A)), mk_empty]
    · simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeRight_apply]
      show ρ (Algebra.TensorProduct.lift iU iV hcomm (1 ⊗ₜ[R] mk _ u B)) = 1 ⊗ₜ[R] mk _ u B
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hiV,
        hρ' _ (.empty U) B (isOpensPart_empty (hoff' B)) (isOpensPart_pushOpens sV B), mk_empty]
  · refine algHom_ext fun α => ?_
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      hρ' α _ _ (pA α) (pB α), Algebra.TensorProduct.lift_tmul]
    exact hpair _ _ α (pA α) (pB α)

end StatedSkeinAlgebra

end Canon.Skein

end
