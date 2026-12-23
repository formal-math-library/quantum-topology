import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Links3.Comodule.GroupLikeBasis
import Canon.Published3.Comodule.Subcomodule

/-!
# Tests of subcomodules and quotient comodules

* The coaction of a subcomodule is that of the comodule, and the coaction of a quotient comodule is
  that of the comodule modulo the subspace.
* Every injective map of comodules is the inclusion of a subcomodule, and every surjective one is
  the projection onto a quotient comodule.
* The subcomodule on the kernel of a map and the quotient comodule by its image are the kernel and
  the cokernel in the category of comodules.
* Example: in a coalgebra with a basis of three group-like elements, each of them spans a
  subcomodule, but the sum of two of them does not.
-/

namespace Published3.ComoduleSanity

open CategoryTheory TensorProduct

universe u v

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]
  {M N : FDComod k A}

section Structure

variable (W : Submodule k M) (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A))

/-- The inclusion of a subcomodule. -/
noncomputable def inclusion : subcomodule M W hW ⟶ M :=
  FDComod.ofStableι M W _

/-- The inclusion is that of the subspace. -/
theorem toLinearMap_inclusion : FDComod.Hom.toLinearMap (inclusion W hW) = W.subtype :=
  rfl

/-- The projection onto a quotient comodule. -/
noncomputable def projection : M ⟶ quotientComodule M W hW :=
  FDComod.ofSurjectiveπ M W.mkQ W.mkQ_surjective _ _

/-- The projection is that of the quotient space. -/
theorem toLinearMap_projection : FDComod.Hom.toLinearMap (projection W hW) = W.mkQ :=
  rfl

/-- The coaction of a subcomodule is the coaction of the comodule. -/
theorem rTensor_subtype_coact (w : W) :
    W.subtype.rTensor A ((subcomodule M W hW).coact w) = M.coact w :=
  (FDComod.Hom.comm_apply (inclusion W hW) w).symm

/-- The coaction of a class is the class of the coaction. -/
theorem coact_mkQ (m : M) :
    (quotientComodule M W hW).coact (W.mkQ m) = W.mkQ.rTensor A (M.coact m) :=
  rfl

/-- The inclusion of a subcomodule and the projection onto the quotient by it form a short exact
sequence. -/
theorem shortExact : ∃ w : inclusion W hW ≫ projection W hW = 0,
    (ShortComplex.mk (inclusion W hW) (projection W hW) w).ShortExact := by
  have w : inclusion W hW ≫ projection W hW = 0 :=
    FDComod.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero W).2 x.2)
  exact ⟨w, FDComod.shortExact_of_range_eq_ker _ _ w Subtype.val_injective W.mkQ_surjective
    (W.range_subtype.trans W.ker_mkQ.symm)⟩

end Structure

section Maps

variable (f : M ⟶ N)

/-- The coaction sends the kernel `K` of a map into `K ⊗ A`. -/
theorem coact_mem_ker : ∀ m ∈ LinearMap.ker (FDComod.Hom.toLinearMap f), M.coact m ∈
    LinearMap.range ((LinearMap.ker (FDComod.Hom.toLinearMap f)).subtype.rTensor A) :=
  fun m hm => FDComod.coact_mem_range_rTensor_ker f ⟨m, hm⟩

/-- The coaction sends the image `I` of a map into `I ⊗ A`. -/
theorem coact_mem_range : ∀ n ∈ LinearMap.range (FDComod.Hom.toLinearMap f), N.coact n ∈
    LinearMap.range ((LinearMap.range (FDComod.Hom.toLinearMap f)).subtype.rTensor A) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨(FDComod.Hom.toLinearMap f).rangeRestrict.rTensor A (M.coact m),
    (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans (FDComod.Hom.comm_apply f m).symm⟩

/-- The subcomodule on the kernel of a map is its kernel in the category of comodules. -/
theorem isLimit_ker : ∃ w : inclusion _ (coact_mem_ker f) ≫ f = 0,
    Nonempty (Limits.IsLimit (Limits.KernelFork.ofι (inclusion _ (coact_mem_ker f)) w)) :=
  ⟨FDComod.kernelι_comp f, ⟨FDComod.kernelIsLimit f⟩⟩

/-- The quotient comodule by the image of a map is its cokernel in the category of comodules. -/
theorem isColimit_range : ∃ w : f ≫ projection _ (coact_mem_range f) = 0,
    Nonempty (Limits.IsColimit
      (Limits.CokernelCofork.ofπ (projection _ (coact_mem_range f)) w)) :=
  ⟨FDComod.comp_cokernelπ f, ⟨FDComod.cokernelIsColimit f⟩⟩

/-- An injective map of comodules is the inclusion of the subcomodule on its image. -/
theorem exists_iso_range (hf : Function.Injective (FDComod.Hom.toLinearMap f)) :
    ∃ e : M ≅ subcomodule N _ (coact_mem_range f), e.hom ≫ inclusion _ (coact_mem_range f) = f := by
  let I := LinearMap.range (FDComod.Hom.toLinearMap f)
  have comm (m : M) : (subcomodule N I (coact_mem_range f)).coact
      ((FDComod.Hom.toLinearMap f).rangeRestrict m) =
        (FDComod.Hom.toLinearMap f).rangeRestrict.rTensor A (M.coact m) := by
    apply FDComod.rTensor_injective A (i := I.subtype) Subtype.val_injective
    rw [rTensor_subtype_coact, ← LinearMap.rTensor_comp_apply]
    exact FDComod.Hom.comm_apply f m
  exact ⟨FDComod.isoOfBijective (N := subcomodule N I (coact_mem_range f))
    (FDComod.ofHom (FDComod.Hom.toLinearMap f).rangeRestrict (LinearMap.ext comm))
      ⟨fun m n h => hf (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict _⟩, rfl⟩

/-- A surjective map of comodules is the projection onto the quotient by its kernel. -/
theorem exists_iso_ker (hf : Function.Surjective (FDComod.Hom.toLinearMap f)) :
    ∃ e : quotientComodule M _ (coact_mem_ker f) ≅ N,
      projection _ (coact_mem_ker f) ≫ e.hom = f := by
  let K := LinearMap.ker (FDComod.Hom.toLinearMap f)
  have comm (m : M) : N.coact (K.liftQ (FDComod.Hom.toLinearMap f) le_rfl (K.mkQ m)) =
      (K.liftQ (FDComod.Hom.toLinearMap f) le_rfl).rTensor A
        ((quotientComodule M K (coact_mem_ker f)).coact (K.mkQ m)) := by
    rw [coact_mkQ, ← LinearMap.rTensor_comp_apply, Submodule.liftQ_mkQ]
    exact FDComod.Hom.comm_apply f m
  refine ⟨FDComod.isoOfBijective (M := quotientComodule M K (coact_mem_ker f))
    (FDComod.ofHom (K.liftQ (FDComod.Hom.toLinearMap f) le_rfl)
      ((LinearMap.cancel_right K.mkQ_surjective).1 (LinearMap.ext comm))) ⟨?_, fun n => ?_⟩, rfl⟩
  · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  · obtain ⟨m, rfl⟩ := hf n
    exact ⟨K.mkQ m, rfl⟩

end Maps

section Example

open groupLikeComodule

/-- Let a coalgebra with three group-like elements as a basis coact on itself.  The subcomodule on
the line of one of them has dimension one, and the quotient by it has dimension two. -/
theorem finrank_line (i : Fin 3) :
    Module.finrank ℚ (subcomodule _ _ (coact_mem_span_point ℚ i)) = 1 ∧
      Module.finrank ℚ (quotientComodule _ _ (coact_mem_span_point ℚ i)) = 2 := by
  refine ⟨finrank_span_point ℚ i, ?_⟩
  have h := Submodule.finrank_quotient_add_finrank (Submodule.span ℚ {point ℚ i})
  rw [finrank_span_point, finrank_eq] at h
  exact Nat.succ_injective h

/-- The sum of two group-like elements does not span a subcomodule. -/
theorem not_coact_mem : ¬ ∀ w ∈ Submodule.span ℚ {point ℚ (0 : Fin 3) + point ℚ 1},
    (groupLikeComodule ℚ (Fin 3)).coact w ∈ LinearMap.range
      ((Submodule.span ℚ {point ℚ (0 : Fin 3) + point ℚ 1}).subtype.rTensor (Fin 3 →₀ ℚ)) := by
  intro h
  obtain ⟨t, ht⟩ := h _ (Submodule.mem_span_singleton_self _)
  let φ : (Fin 3 →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply 0 - Finsupp.lapply 1
  have h0 : φ (Finsupp.single 0 1) = 1 := by simp [φ]
  have h1 : φ (Finsupp.single 1 1) = -1 := by simp [φ]
  let ψ : groupLikeComodule ℚ (Fin 3) →ₗ[ℚ] ℚ := φ
  have hψ : ψ ∘ₗ (Submodule.span ℚ {point ℚ (0 : Fin 3) + point ℚ 1}).subtype = 0 := by
    ext ⟨w, hw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine (map_smul ψ c _).trans ?_
    rw [map_add, show ψ (point ℚ 0) = 1 from h0, show ψ (point ℚ 1) = -1 from h1, add_neg_cancel,
      smul_zero]
    rfl
  have h2 := congrArg (ψ.rTensor (Fin 3 →₀ ℚ)) ht
  rw [← LinearMap.rTensor_comp_apply, hψ, LinearMap.rTensor_zero, LinearMap.zero_apply, map_add,
    coact_point, coact_point, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    show ψ (point ℚ 0) = 1 from h0, show ψ (point ℚ 1) = -1 from h1] at h2
  simpa using DFunLike.congr_fun (congrArg (TensorProduct.lid ℚ (Fin 3 →₀ ℚ)) h2) 0

end Example

end Published3.ComoduleSanity
