import Canon.Skein.Algebra.Stacking

noncomputable section

open Set LaurentPolynomial SurfaceFramedLink Kauffman
open scoped Manifold ContDiff Pointwise

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingFurtherChecks

section Generation

variable {R X : Type*} [CommRing R] (r : FreeAlgebra R X → FreeAlgebra R X → Prop)

/-- In a quotient `RingQuot r` of the free algebra `R⟨X⟩`, if `1` is the class of a generator and
the product of the classes of two generators is always the class of a generator, then every
element is an `R`-linear combination of classes of generators. -/
theorem mem_span_classes (h1 : ∃ c, RingQuot.mkAlgHom R r (FreeAlgebra.ι R c) = 1)
    (hmul : ∀ c₁ c₂, ∃ c, RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₁) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₂) = RingQuot.mkAlgHom R r (FreeAlgebra.ι R c))
    (x : RingQuot r) :
    x ∈ Submodule.span R (range fun c => RingQuot.mkAlgHom R r (FreeAlgebra.ι R c)) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R r x
  induction a using FreeAlgebra.induction with
  | grade0 s =>
    obtain ⟨c, hc⟩ := h1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  | grade1 c => exact Submodule.subset_span ⟨c, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    have hG : (range fun c => RingQuot.mkAlgHom R r (FreeAlgebra.ι R c)) *
        (range fun c => RingQuot.mkAlgHom R r (FreeAlgebra.ι R c)) ⊆
        range fun c => RingQuot.mkAlgHom R r (FreeAlgebra.ι R c) := by
      rintro _ ⟨_, ⟨c₁, rfl⟩, _, ⟨c₂, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := hmul c₁ c₂
      exact ⟨c, hc.symm⟩
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono hG h
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- In a quotient `RingQuot r` of the free algebra `R⟨X⟩` as in `mem_span_classes`, if the classes
of any two generators commute, then the quotient is commutative. -/
theorem mul_comm_of_classes (h1 : ∃ c, RingQuot.mkAlgHom R r (FreeAlgebra.ι R c) = 1)
    (hmul : ∀ c₁ c₂, ∃ c, RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₁) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₂) = RingQuot.mkAlgHom R r (FreeAlgebra.ι R c))
    (hcomm : ∀ c₁ c₂, RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₁) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₂) =
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₂) * RingQuot.mkAlgHom R r (FreeAlgebra.ι R c₁))
    (x y : RingQuot r) : x * y = y * x := by
  have hgen : ∀ c, ∀ z ∈ Submodule.span R (range fun c => RingQuot.mkAlgHom R r
      (FreeAlgebra.ι R c)), RingQuot.mkAlgHom R r (FreeAlgebra.ι R c) * z =
      z * RingQuot.mkAlgHom R r (FreeAlgebra.ι R c) := by
    intro c z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c', rfl⟩ := hw
      exact hcomm c c'
    | zero => rw [mul_zero, zero_mul]
    | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul s a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]
  have hy := mem_span_classes r h1 hmul y
  induction mem_span_classes r h1 hmul x using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c, rfl⟩ := hw
    exact hgen c y hy
  | zero => rw [mul_zero, zero_mul]
  | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | smul s a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

end Generation

section Stacking

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))

/-- In `K(Σ × [0,1], -1)` (`SkeinAlgebraNegOne` of the module `Canon.Skein.Algebra.Stacking`): if
any two classes of framed links in `F × (-1,1)` have representatives, the first at positive
height and the second at negative height, whose union is the ribbon of a framed link, then
`SkeinAlgebra.ofSkeinModule F o ℂ (-1)` from the skein module at `-1` is surjective.
Catalogue: qt-def-stacking-product-on-a-skein-algebra. -/
theorem skeinAlgebraNegOne_ofSkeinModule_surjective_of_separated
    (hs : ∀ c₁ c₂ : FramedLinkClass (F × 𝕀), ∃ L₁ L₂ L : FramedLink (F × 𝕀),
      Quot.mk _ L₁ = c₁ ∧ Quot.mk _ L₂ = c₂ ∧ (∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) ∧
        (∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0) ∧ L.ribbon = L₁.ribbon ∪ L₂.ribbon) :
    Function.Surjective (SkeinAlgebra.ofSkeinModule F o ℂ (-1)) := by
  have h1 : ∃ c, RingQuot.mkAlgHom ℂ (stackRel F o ℂ (-1)) (FreeAlgebra.ι ℂ c) = 1 :=
    ⟨Quot.mk _ (FramedLink.empty (F × 𝕀)), (RingQuot.mkAlgHom_rel ℂ
      (s := stackRel F o ℂ (-1)) (Or.inr (Or.inl ⟨_, Set.eq_empty_iff_forall_notMem.2
        fun _ ⟨k, _⟩ => Empty.elim k, rfl, rfl⟩))).trans (map_one _)⟩
  have hmul : ∀ c₁ c₂, ∃ c, RingQuot.mkAlgHom ℂ (stackRel F o ℂ (-1)) (FreeAlgebra.ι ℂ c₁) *
      RingQuot.mkAlgHom ℂ (stackRel F o ℂ (-1)) (FreeAlgebra.ι ℂ c₂) =
      RingQuot.mkAlgHom ℂ (stackRel F o ℂ (-1)) (FreeAlgebra.ι ℂ c) := by
    intro c₁ c₂
    obtain ⟨L₁, L₂, L, rfl, rfl, hp, hn, hL⟩ := hs c₁ c₂
    exact ⟨Quot.mk _ L, (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel ℂ
      (s := stackRel F o ℂ (-1)) (Or.inl ⟨L₁, L₂, L, hp, hn, hL, rfl, rfl⟩))⟩
  intro x
  have hx := mem_span_classes (stackRel F o ℂ (-1)) h1 hmul x
  have hle : Submodule.span ℂ (range fun c => RingQuot.mkAlgHom ℂ (stackRel F o ℂ (-1))
      (FreeAlgebra.ι ℂ c)) ≤ LinearMap.range (SkeinAlgebra.ofSkeinModule F o ℂ (-1)) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine ⟨Submodule.Quotient.mk (Finsupp.single c 1), ?_⟩
    simp only [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
      Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  exact hle hx

end Stacking

end StackingFurtherChecks
