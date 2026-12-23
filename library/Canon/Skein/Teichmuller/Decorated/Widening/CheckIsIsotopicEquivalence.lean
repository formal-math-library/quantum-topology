import Canon.Skein.Teichmuller.Decorated


namespace SkeinTeichmullerDecoratedCheck

open PuncturedSurface PuncturedSurface.DecoratedIdealTriangulation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

theorem isIsotopic_equivalence (o : DiscOrientation S.carrier) :
    Equivalence fun τ τ' : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o} =>
      IsIsotopic τ.1 τ'.1 := by
  have hrefl (τ : S.DecoratedIdealTriangulation) : IsIsotopic τ τ :=
    ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), Equiv.refl _, fun _ => ⟨Homeomorph.refl _, fun _ _ => Iff.rfl, rfl⟩⟩
  have hsymm {τ τ' : S.DecoratedIdealTriangulation} (h : IsIsotopic τ τ') :
      IsIsotopic τ' τ := by
    obtain ⟨g, hg, ν, hν⟩ := h
    refine ⟨g⁻¹, Homeomorph.IsotopicThrough.inv_one hg, ν.symm, fun f => ?_⟩
    obtain ⟨φ, hφ, e⟩ := hν (ν.symm f)
    rw [Equiv.apply_symm_apply] at e
    refine ⟨φ.symm, fun x j => ?_, ?_⟩
    · have := (hφ (φ.symm x) j).symm
      rwa [φ.apply_symm_apply] at this
    · funext x
      have := congrFun e (φ.symm x)
      simp only [Function.comp_apply, φ.apply_symm_apply] at this
      simp only [Function.comp_apply, this, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
  have htrans {τ τ' τ'' : S.DecoratedIdealTriangulation} (h₁ : IsIsotopic τ τ')
      (h₂ : IsIsotopic τ' τ'') : IsIsotopic τ τ'' := by
    obtain ⟨g, hg, ν, hν⟩ := h₁
    obtain ⟨g', hg', ν', hν'⟩ := h₂
    refine ⟨g' * g, Homeomorph.IsotopicThrough.mul_one hg' hg, ν.trans ν', fun f => ?_⟩
    obtain ⟨φ, hφ, e⟩ := hν f
    obtain ⟨φ', hφ', e'⟩ := hν' (ν f)
    refine ⟨φ'.trans φ, fun x j => (hφ (φ' x) j).trans (hφ' x j), ?_⟩
    funext x
    have h1 := congrFun e' x
    have h2 := congrFun e (φ' x)
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [Equiv.trans_apply, h1, h2]
    rfl
  exact ⟨fun τ => hrefl τ.1, hsymm, htrans⟩

end SkeinTeichmullerDecoratedCheck
