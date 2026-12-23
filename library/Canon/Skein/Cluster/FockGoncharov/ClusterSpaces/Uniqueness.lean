import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace MonomialGluing

theorem functionFieldPullback_congr_apply {Z Y : Scheme.{0}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] {f g : Z ⟶ Y} [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g)
    (F : Y.functionField) : f.functionFieldPullback.hom F = g.functionFieldPullback.hom F := by
  subst h
  rfl

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

theorem functionFieldPullback_comp_apply {Z Y : Scheme.{0}} [IsIntegral Z] [IrreducibleSpace Y]
    (f : Z ⟶ Y) (g : Y ⟶ torusScheme ℤ Λ) [IsOpenImmersion f] [IsOpenImmersion g]
    (F : (torusScheme ℤ Λ).functionField) :
    (f ≫ g).functionFieldPullback.hom F =
      f.functionFieldPullback.hom (g.functionFieldPullback.hom F) := by
  have h : (f ≫ g).functionFieldPullback.hom =
      f.functionFieldPullback.hom.comp g.functionFieldPullback.hom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ Λ))
      (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply]
    rw [algebraMap_eq_germ, ← appTop_germ, ← appTop_germ, ← appTop_germ, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  exact RingHom.congr_fun h F

theorem functionFieldPullback_id_apply (F : (torusScheme ℤ Λ).functionField) :
    (Scheme.Hom.functionFieldPullback (𝟙 (torusScheme ℤ Λ))).hom F = F := by
  have h : (Scheme.Hom.functionFieldPullback (𝟙 (torusScheme ℤ Λ))).hom = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ Λ))
      (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [algebraMap_eq_germ, ← appTop_germ, Scheme.Hom.id_appTop]
    rfl
  exact RingHom.congr_fun h F

theorem monomialPullback_injective {Λ₁ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
    {e₁ e₂ : Λ ≃+ Λ₁}
    (h : latticeTorus.monomialPullback e₁ = latticeTorus.monomialPullback e₂) : e₁ = e₂ := by
  classical
  ext v
  by_contra hne
  have h1 := congrArg (fun φ : (torusScheme ℚ Λ).functionField ≃+* _ =>
    φ (algebraMap (AddMonoidAlgebra ℚ Λ) _ (AddMonoidAlgebra.single v 1))) h
  simp only [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single] at h1
  have h3 := congrArg (fun p : AddMonoidAlgebra ℚ Λ₁ => p.coeff (e₁ v))
    (IsFractionRing.injective (AddMonoidAlgebra ℚ Λ₁) _ h1)
  simp only [AddMonoidAlgebra.coeff_single] at h3
  simp only [Finsupp.single_apply, if_neg (Ne.symm hne)] at h3
  norm_num at h3

end MonomialGluing

namespace AlgebraicGeometry.PositiveSpace

open MonomialGluing

variable {X : PositiveSpace.{0}} {α₀ : X.G}

theorem MonomialTransitions.eq (M N : X.MonomialTransitions α₀) : M = N := by
  obtain ⟨e₁, h₁⟩ := M
  obtain ⟨e₂, h₂⟩ := N
  have h : e₁ = e₂ := funext fun c => monomialPullback_injective ((h₁ c).symm.trans (h₂ c))
  subst h
  rfl

theorem MonomialTransitions.functionFieldPullback_transition (M : X.MonomialTransitions α₀)
    (c d : Σ α : X.G, α ⟶ α₀) (F : (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField) :
    latticeTorus.functionFieldEquiv _
        ((M.chart d ≫ inv (M.chart c)).functionFieldPullback.hom F) =
      (X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F) := by
  have hF : (M.chart c).functionFieldPullback.hom
      ((inv (M.chart c)).functionFieldPullback.hom F) = F :=
    (functionFieldPullback_comp_apply _ _ F).symm.trans
      ((functionFieldPullback_congr_apply (IsIso.hom_inv_id (M.chart c)) F).trans
        (functionFieldPullback_id_apply F))
  rw [functionFieldPullback_comp_apply, M.pullback_chart c d, hF]

theorem MonomialTransitions.chart_eq (M : X.MonomialTransitions α₀) (G : X.GluedScheme α₀)
    (c d : Σ α : X.G, α ⟶ α₀) : G.chart d = M.chart d ≫ inv (M.chart c) ≫ G.chart c := by
  have h := G.maximal c d ⊤
    ((⊤ : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens).ι ≫ M.chart d ≫ inv (M.chart c)) fun F => by
      rw [functionFieldPullback_comp_apply]
      congr 1
      rw [RingEquiv.eq_symm_apply]
      exact M.functionFieldPullback_transition c d F
  simp only [Category.assoc] at h
  rw [← Scheme.topIso_hom] at h
  exact (cancel_epi _).1 h

theorem MonomialTransitions.isIso_gluedChart (M : X.MonomialTransitions α₀)
    (G : X.GluedScheme α₀) (c : Σ α : X.G, α ⟶ α₀) : IsIso (G.chart c) := by
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.2 fun x _ => ?_)
  have hx : x ∈ ⨆ d, (G.chart d).opensRange := by
    rw [G.iSup_opensRange]
    trivial
  obtain ⟨d, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine ⟨(M.chart d ≫ inv (M.chart c)) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, Category.assoc, ← M.chart_eq G c d]

def MonomialTransitions.gluedSchemeIso (M : X.MonomialTransitions α₀) (G : X.GluedScheme α₀) :
    M.gluedScheme.toScheme ≅ G.toScheme :=
  (@asIso _ _ _ _ (M.chart ⟨α₀, 𝟙 α₀⟩) (M.isIso_chart _)).symm ≪≫
    @asIso _ _ _ _ (G.chart ⟨α₀, 𝟙 α₀⟩) (M.isIso_gluedChart G _)

theorem MonomialTransitions.gluedSchemeIso_chart (M : X.MonomialTransitions α₀)
    (G : X.GluedScheme α₀) (c : Σ α : X.G, α ⟶ α₀) :
    M.gluedScheme.chart c ≫ (M.gluedSchemeIso G).hom = G.chart c :=
  (M.chart_eq G ⟨α₀, 𝟙 α₀⟩ c).symm

theorem MonomialTransitions.gluedSchemeIso_unique (M : X.MonomialTransitions α₀)
    (G : X.GluedScheme α₀) (c : Σ α : X.G, α ⟶ α₀) (h : M.gluedScheme.toScheme ⟶ G.toScheme)
    (hc : M.gluedScheme.chart c ≫ h = G.chart c) : h = (M.gluedSchemeIso G).hom := by
  have : IsIso (M.gluedScheme.chart c) := M.isIso_chart c
  rw [← M.gluedSchemeIso_chart G c] at hc
  exact (cancel_epi _).1 hc

end AlgebraicGeometry.PositiveSpace

namespace ClusterEnsemble.LatticeSeed

open MonomialGluing AlgebraicGeometry.PositiveSpace

variable {Λ : Type} [AddCommGroup Λ]

def xClusterSchemeIsoOfRankOne (s : LatticeSeed (Fin 1) Λ)
    (G : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    (xClusterSchemeOfRankOne s).toScheme ≅ G.toScheme :=
  (xMonomialTransitionsOfRankOne s).gluedSchemeIso G

theorem xClusterSchemeIsoOfRankOne_chart (s : LatticeSeed (Fin 1) Λ)
    (G : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩)
    (c : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩) :
    (xClusterSchemeOfRankOne s).chart c ≫ (xClusterSchemeIsoOfRankOne s G).hom = G.chart c :=
  (xMonomialTransitionsOfRankOne s).gluedSchemeIso_chart G c

end ClusterEnsemble.LatticeSeed
