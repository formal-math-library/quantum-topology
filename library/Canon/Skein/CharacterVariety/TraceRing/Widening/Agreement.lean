import Canon.Skein.CharacterVariety.TraceRing.Sanity

namespace Matrix.GeneralLinearGroup

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

omit [IsAlgClosed k] in
/-- Dictionary (right action), the other side: `conj g ∘ conj g⁻¹ = id`; with
`conj_inv_comp_conj`, `conj g⁻¹` is the two-sided inverse of `conj g`.
See more: Sikora, Character varieties, §12, unnumbered, p. 21.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_comp_conj_inv (g : G) :
    (RepresentationAlgebra.conj Γ G g).comp (RepresentationAlgebra.conj Γ G g⁻¹) =
      AlgHom.id k _ := by
  rw [← conj_mul, inv_mul_cancel, conj_one]

omit [IsAlgClosed k] in
/-- Dictionary: `g ↦ conj g⁻¹` is a left action, `conj (g h)⁻¹ = conj g⁻¹ ∘ conj h⁻¹`.
See more: Sikora, Character varieties, §12, unnumbered, p. 21.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_inv_mul_inv (g h : G) :
    RepresentationAlgebra.conj Γ G (g * h)⁻¹ =
      (RepresentationAlgebra.conj Γ G g⁻¹).comp (RepresentationAlgebra.conj Γ G h⁻¹) := by
  rw [_root_.mul_inv_rev, conj_mul]

omit [IsAlgClosed k] in
/-- Dictionary (naturality): for `ρ : Γ → G(A)` and `g ∈ G`, read in `G(A)` through `k → A`,
the classifying map of `ρ` composed with `conj g` is the classifying map of
`γ ↦ g ρ(γ) g⁻¹`: `(lift ρ) ∘ conj g = lift (γ ↦ g ρ(γ) g⁻¹)`.
See more: Sikora, Character varieties, §12, unnumbered, p. 21.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem lift_comp_conj_eq_lift_conj {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) (g : G) :
    (RepresentationAlgebra.lift ρ).comp (RepresentationAlgebra.conj Γ G g) =
      RepresentationAlgebra.lift ((MulAut.conj (⟨map (algebraMap k A) (g : GL n k),
        fun q hq => by
          change aeval (algebraMap k A ∘
            fun ij : n × n => ((g : GL n k) : Matrix n n k) ij.1 ij.2) q = 0
          rw [aeval_algebraMap_apply, hq _ ⟨g, g.2, rfl⟩, map_zero]⟩ :
        points G A)).toMonoidHom.comp ρ) := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
  have hU : (RepresentationAlgebra.universalMatrix (G := G) γ).map
      (RepresentationAlgebra.lift ρ) = ((ρ γ : GL n A) : Matrix n n A) := by
    ext a b
    exact (aeval_X _ (γ, a, b)).trans rfl
  have hk : ∀ B : Matrix n n k, (B.map (algebraMap k (RepresentationAlgebra Γ G))).map
      (RepresentationAlgebra.lift ρ) = B.map (algebraMap k A) := fun B => by
    ext a b
    exact (RepresentationAlgebra.lift ρ).commutes (B a b)
  have h := congrFun (congrFun (congrArg (AlgHom.mapMatrix (RepresentationAlgebra.lift ρ))
    (conj_universalMatrix Γ G g γ)) i) j
  simp only [map_mul, AlgHom.mapMatrix_apply, hk, hU] at h
  refine h.trans ?_
  simp only [RepresentationAlgebra.lift, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.liftₐ_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  erw [Ideal.Quotient.lift_mk, aeval_X]
  rw [← map_inv]
  rfl
