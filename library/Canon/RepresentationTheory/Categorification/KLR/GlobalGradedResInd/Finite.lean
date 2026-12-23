import Canon.RepresentationTheory.Categorification.KLR.GradedInd

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke TensorProduct

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

/-- `{(ν,ν′) | ν + ν′ ∈ S}` is finite when `S` is.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem add_preimage_finite [DecidableEq I] {S : Set (I →₀ ℕ)} (hS : S.Finite) :
    {p : (I →₀ ℕ) × (I →₀ ℕ) | p.1 + p.2 ∈ S}.Finite := by
  refine (hS.biUnion fun μ _ => (Finset.HasAntidiagonal.antidiagonal μ).finite_toSet).subset ?_
  intro p hp
  exact Set.mem_biUnion hp (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

attribute [local instance] indModuleK

/-- `[a ⊗ b n] = a ι(b) · [1 ⊗ n]` in `Ind N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem mk_tmul_smul (N : G.GradedKlrPairModule.{v} k ν ν') (a : G.KlrHull k μ.degree)
    (b : G.KlrPairHull k ν ν') (n : N.carrier) :
    Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
      (a ⊗ₜ[ℤ] (b • n)) = Submodule.Quotient.mk ((a * ι.toHom b) ⊗ₜ[ℤ] n) :=
  ((Submodule.Quotient.eq _).2 (ι.rel_mem N a b n)).symm

/-- `Ind` keeps finite generation: the classes `[1 ⊗ n_i]` of generators `n_i` of `N` generate
`Ind N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16); §3.1, p. 35. -/
theorem gradedInd_finite (N : G.KlrPairMod.{v} k ν ν') :
    Module.Finite (G.KlrHull k μ.degree) (ι.gradedInd N.obj).carrier := by
  classical
  change Module.Finite (G.KlrHull k μ.degree) (ι.ind.obj ((forgetPair G k ν ν').obj N.obj))
  have := N.property
  obtain ⟨n, s, hs⟩ :=
    Module.Finite.exists_fin (R := G.KlrPairHull k ν ν') (M := N.obj.carrier)
  let Q := NonUnitalRingHom.inducedRelations ι.ringHom N.obj.carrier
  let g : Fin n → (G.KlrHull k μ.degree ⊗[ℤ] N.obj.carrier) ⧸ Q := fun i =>
    Submodule.Quotient.mk ((1 : G.KlrHull k μ.degree) ⊗ₜ[ℤ] s i)
  have hmk (a : G.KlrHull k μ.degree) (m : N.obj.carrier) :
      m ∈ Submodule.span (G.KlrPairHull k ν ν') (Set.range s) →
      (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m) : (G.KlrHull k μ.degree ⊗[ℤ] N.obj.carrier) ⧸ Q) ∈
        Submodule.span (G.KlrHull k μ.degree) (Set.range g) := by
    intro hm
    induction hm using Submodule.span_induction generalizing a with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      have : (Submodule.Quotient.mk (a ⊗ₜ[ℤ] s i) :
          (G.KlrHull k μ.degree ⊗[ℤ] N.obj.carrier) ⧸ Q) = a • g i := by
        rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i, rfl⟩)
    | zero => rw [tmul_zero, Submodule.Quotient.mk_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [tmul_add, Submodule.Quotient.mk_add]; exact add_mem (hx a) (hy a)
    | smul b x _ hx => rw [ι.mk_tmul_smul N.obj]; exact hx _
  let S := (Submodule.span (G.KlrHull k μ.degree) (Set.range g)).comap Q.mkQ
  have hall : S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul a m => exact hmk a m (hs ▸ Submodule.mem_top)
    | add z z' hz hz' => exact S.add_mem (hz Submodule.mem_top) (hz' Submodule.mem_top)
  have hspan : Submodule.span (G.KlrHull k μ.degree) (Set.range g) = ⊤ :=
    eq_top_iff.2 fun x _ => Submodule.Quotient.induction_on Q x fun z =>
      (show z ∈ S from hall ▸ Submodule.mem_top)
  exact ⟨Submodule.fg_def.2 ⟨Set.range g, Set.finite_range g, hspan⟩⟩

/-- `Ind` of a zero module is zero: `a ⊗ 0 = 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem gradedInd_eq_zero (N : G.GradedKlrPairModule.{v} k ν ν') (hN : ∀ n : N.carrier, n = 0)
    (y : (ι.gradedInd N).carrier) : y = 0 := by
  let Q := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier
  let S := (⊥ : Submodule (G.KlrHull k μ.degree) ((G.KlrHull k μ.degree ⊗[ℤ] N.carrier) ⧸ Q)).comap
    Q.mkQ
  have hall : S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul a m =>
      rw [hN m, tmul_zero]
      exact S.zero_mem
    | add z z' hz hz' => exact S.add_mem (hz Submodule.mem_top) (hz' Submodule.mem_top)
  refine Submodule.Quotient.induction_on Q y fun z => ?_
  exact (Submodule.mem_bot (G.KlrHull k μ.degree)).1 (show z ∈ S from hall ▸ Submodule.mem_top)

end KlrParabolicInclusion

/-- A graded pair module that is a zero object has only the zero vector.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem KlrPairMod.eq_zero_of_isZero {ν ν' : I →₀ ℕ} {N : G.KlrPairMod.{v} k ν ν'} (hN : IsZero N)
    (n : N.obj.carrier) : n = 0 :=
  congrArg (fun f : N ⟶ N => f.hom.hom n) (hN.eq_of_src (𝟙 N) (ObjectProperty.homMk 0))

/-- A graded module with only the zero vector is a zero object of `R(μ)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
theorem KlrMod.isZero_of_eq_zero {μ : I →₀ ℕ} {M : G.KlrMod.{v} k μ}
    (hM : ∀ x : M.obj.carrier, x = 0) : IsZero M := by
  refine IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) M
    ⟨fun Y => ⟨⟨⟨0⟩, fun f => GradedKlrModule.Hom.ext (LinearMap.ext fun x => ?_)⟩⟩,
      fun Y => ⟨⟨⟨0⟩, fun f => GradedKlrModule.Hom.ext (LinearMap.ext fun x => hM _)⟩⟩⟩
  rw [hM x]
  exact (map_zero f.hom).trans (map_zero (0 : M.obj ⟶ Y).hom).symm

end SimpleGraph
