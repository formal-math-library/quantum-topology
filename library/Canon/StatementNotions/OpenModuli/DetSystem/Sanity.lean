/-
Tests for the local system of determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.AnnulusCohomology
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ExchangedDiscs
import Canon.StatementNotions.OpenModuli.DetSystem

/-!
# Tests for the local system of determinant lines

* The line has rank one: its degree over simply connected surfaces and over an annulus.
* The maps are isomorphisms, and automorphisms act by determinants; the exchange of two discs.
* Comparison with exterior powers.
* The powers of the lines are their tensor powers.
-/

noncomputable section

namespace StatementNotions.OpenModuli.DetSystemSanity

universe u

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Opposite Set
open scoped TensorProduct

variable {L : Type u} {α β : OpenClosedBoundary L} (K : Type u) [CommRing K] (d : ℤ)

/-! ### Values -/

theorem degree_of_simplyConnected {n : ℕ} (X : OpenClosedFamily α β n)
    [SimplyConnectedSpace X.carrier] : X.degree = 1 - β.numOpen := by
  rw [OpenClosedFamily.degree, X.finrank_cohomology_of_simplyConnected.1,
    X.finrank_cohomology_of_simplyConnected.2]
  rfl

/-- Over simply connected surfaces with `O` outgoing open boundaries, such as discs and strips, the
line has the degree `d (1 - O)`. -/
theorem nonempty_simplyConnectedEquiv {n : ℕ} (X : OpenClosedFamily α β n)
    [SimplyConnectedSpace X.carrier] :
    Nonempty ((detSystem K d α β).obj (op X.simplex) (d * (1 - β.numOpen)) ≃ₗ[K] K) :=
  (X.nonempty_lineEquiv K d).map (ModuliSimplex.valueEquiv
    (X := X.simplex) (congrArg (d * ·) (degree_of_simplyConnected X).symm)).trans

/-- There is nothing in the other degrees. -/
theorem subsingleton_of_simplyConnected {n : ℕ} (X : OpenClosedFamily α β n)
    [SimplyConnectedSpace X.carrier] {e : ℤ} (he : e ≠ d * (1 - β.numOpen)) :
    Subsingleton ((detSystem K d α β).obj (op X.simplex) e) :=
  ⟨fun s t => Subtype.ext (((s : X.detSections K d e).2 (degree_of_simplyConnected X ▸ he)).trans
    ((t : X.detSections K d e).2 (degree_of_simplyConnected X ▸ he)).symm)⟩

/-- Over an annulus the line has the degree zero. -/
theorem nonempty_annulusEquiv (L : Type u) (n : ℕ) :
    Nonempty ((detSystem K d _ _).obj (op (ThinAnnulus.family L n).simplex) 0 ≃ₗ[K] K) := by
  have h : (ThinAnnulus.family L n).degree = 0 := by
    rw [OpenClosedFamily.degree, ThinAnnulus.finrank_cohomology L n two_pos,
      ThinAnnulus.finrank_cohomology L n one_lt_two]
    rfl
  exact ((ThinAnnulus.family L n).nonempty_lineEquiv K d).map (ModuliSimplex.valueEquiv
    (X := (ThinAnnulus.family L n).simplex) (by rw [h, mul_zero])).trans

/-! ### Maps -/

variable {X Y : ModuliSimplex α β}

/-- The maps of the local system are isomorphisms. -/
theorem bijective_map (f : X ⟶ Y) (e : ℤ) : Bijective ((detSystem K d α β).map f.op e) :=
  bijective_detSystem_map f e

/-- Automorphisms of a family of surfaces act by the power `d` of their determinants on
cohomology. -/
theorem map_eq_smul (f : X ⟶ X) {ε ε' : ℤˣ}
    (hε : LinearMap.det (relativeCohomology.map ℤ ℤ 0 (ModuliSimplex.total f)
      (mapsTo_empty _ ∅)) = ε)
    (hε' : LinearMap.det (relativeCohomology.map ℤ ℤ 1 (ModuliSimplex.total f)
      (mapsTo_empty _ ∅)) = ε') (e : ℤ) (s : (detSystem K d α β).obj (op X) e) :
    (detSystem K d α β).map f.op e s = (((ε * ε') ^ d : ℤˣ) : ℤ) • s :=
  ModuliSimplex.map_eq_smul K d f hε hε' e s

/-- The exchange of two equal discs acts by `(-1)^d` on their lines, which have the degree `2 d`. -/
theorem exists_map_eq_neg (L : Type u) [Nonempty L] :
    ∃ (X : ModuliSimplex (noBoundaries L).1 (noBoundaries L).1) (f : X ⟶ X),
      Nonempty ((detSystem K d _ _).obj (op X) (2 * d) ≃ₗ[K] K) ∧
        ∀ e s, (detSystem K d _ _).map f.op e s = (d.negOnePow : ℤ) • s :=
  let ⟨X, f, h⟩ := exists_map_eq_negOnePow K d L
  ⟨X.simplex, f, h⟩

/-! ### Comparison with exterior powers -/

/-- The integral cohomology of the surfaces in a family. -/
abbrev cohomology (X : ModuliSimplex α β) (i : ℕ) : Type :=
  relativeCohomology ℤ (ExtendedSimplex X.1 × X.2.carrier) ℤ ∅ i

/-- The pullback of cohomology along a map of simplices. -/
abbrev pullback (f : X ⟶ Y) (i : ℕ) : cohomology Y i →ₗ[ℤ] cohomology X i :=
  relativeCohomology.map ℤ ℤ i (ModuliSimplex.total f) (mapsTo_empty _ ∅)

/-- The line `det (H⁰(Σ) ⊕ K^O) ⊗ (det H¹(Σ))⁻¹` of surfaces `Σ` with the Betti numbers `m` and `n`
and `O` outgoing open boundaries, in terms of exterior powers. -/
abbrev exteriorLine (m n : ℕ) (X : ModuliSimplex α β) : Type u :=
  ⋀[ℤ]^n (cohomology X 1) →ₗ[ℤ]
    K ⊗[ℤ] ⋀[ℤ]^(m + β.numOpen) (cohomology X 0 × (Fin β.numOpen → ℤ))

theorem exists_bases {m n : ℕ} (hm : finrank ℤ (cohomology X 0) = m)
    (hn : finrank ℤ (cohomology X 1) = n) :
    Nonempty (Basis (Fin m) ℤ (cohomology X 0)) ∧ Nonempty (Basis (Fin n) ℤ (cohomology X 1)) := by
  obtain ⟨m', n', ⟨b⟩, ⟨c⟩⟩ := X.2.nonempty_res_empty.elim OpenModuli.exists_bases
  rw [finrank_eq_card_basis b, Fintype.card_fin] at hm
  rw [finrank_eq_card_basis c, Fintype.card_fin] at hn
  subst hm hn
  exact ⟨⟨b⟩, ⟨c⟩⟩

theorem exists_lineEquiv {m n : ℕ} (h : relativeCohomology ℤ X.2.outgoingPart ℤ ∅ 0 ≃ₗ[ℤ]
    (Fin β.numOpen → ℤ)) (hm : finrank ℤ (cohomology X 0) = m)
    (hn : finrank ℤ (cohomology X 1) = n) :
    ∃ e : surfaceLine K 1 X.2.outgoingPart ≃ₗ[K] exteriorLine K m n X,
      IsExterior ((LinearEquiv.refl ℤ _).prodCongr h) e.toLinearMap :=
  (exists_bases hm hn).1.elim fun b => (exists_bases hm hn).2.elim fun c =>
    exists_isExterior _ ((b.prod (Basis.ofEquivFun h)).reindex finSumFinEquiv) c

variable {K} in
/-- The element `a` is the pullback of `b` along `f`, as exterior powers are pulled back. -/
def IsPullback {m n : ℕ} (f : X ⟶ Y) (a : exteriorLine K m n X) (b : exteriorLine K m n Y) : Prop :=
  ∀ w, a (exteriorPower.map n (pullback f 1) w) =
    (exteriorPower.map (m + β.numOpen) ((pullback f 0).prodMap .id)).baseChange K (b w)

/-- The determinant lines are the lines `det (H⁰(Σ) ⊕ K^O) ⊗ (det H¹(Σ))⁻¹` in degree `χ(Σ) - O`,
and they are pulled back like exterior powers. -/
theorem exists_exteriorLineEquiv (m n : ℕ) :
    ∃ e : ∀ X : ModuliSimplex α β, finrank ℤ (cohomology X 0) = m → finrank ℤ (cohomology X 1) = n →
        ((detSystem K 1 α β).obj (op X) (m - n - β.numOpen) ≃ₗ[K] exteriorLine K m n X),
      ∀ {X Y} (f : X ⟶ Y) hX hX' hY hY' s,
        IsPullback f (e X hX hX' ((detSystem K 1 α β).map f.op _ s)) (e Y hY hY' s) := by
  refine (OpenClosedFamily.exists_outgoingEquiv α β).elim fun h hh => ?_
  choose e he using fun (X : ModuliSimplex α β) (hm : finrank ℤ (cohomology X 0) = m)
    (hn : finrank ℤ (cohomology X 1) = n) => exists_lineEquiv K (h X.2) hm hn
  have hd : ∀ X : ModuliSimplex α β, finrank ℤ (cohomology X 0) = m →
      finrank ℤ (cohomology X 1) = n → (m - n - β.numOpen : ℤ) = 1 * X.2.degree := fun X hm hn => by
    rw [one_mul, OpenClosedFamily.degree, hm, hn]
  refine ⟨fun X hm hn => (ModuliSimplex.valueEquiv (hd X hm hn)).trans (e X hm hn),
    fun {X Y} f hX hX' hY hY' s w => ?_⟩
  have hb := exists_bases hY hY'
  obtain ⟨⟨b⟩, ⟨c⟩⟩ := hb
  have hf := ModuliSimplex.isLineIso_total f
  exact (he Y hY hY').map (he X hX hX') ((b.prod (Basis.ofEquivFun (h Y.2))).reindex finSumFinEquiv) c
    ((LinearEquiv.ofBijective _ (hf.1 0 two_pos)).prodCongr (LinearEquiv.ofBijective _ hf.2))
    (LinearEquiv.ofBijective _ (hf.1 1 one_lt_two)) ((pullback f 0).prodMap .id)
    (fun v => Prod.ext rfl (hh _ (ModuliSimplex.mapsTo_total f)
      (ModuliSimplex.exists_total_outgoingMap f) v.2).symm) (s : Y.2.detSections K 1 _).1 w

/-- The powers of the determinant lines are their tensor powers. -/
theorem exists_tensorEquiv (d d' : ℤ) :
    ∃ μ : ∀ (X : ModuliSimplex α β) (e e' : ℤ), (detSystem K d α β).obj (op X) e →ₗ[K]
        (detSystem K d' α β).obj (op X) e' →ₗ[K] (detSystem K (d + d') α β).obj (op X) (e + e'),
      (∀ {X Y} (f : X ⟶ Y) e e' s t, μ X e e' ((detSystem K d α β).map f.op e s)
          ((detSystem K d' α β).map f.op e' t) =
            (detSystem K (d + d') α β).map f.op (e + e') (μ Y e e' s t)) ∧
        ∀ X, Bijective (TensorProduct.lift (μ X (d * X.2.degree) (d' * X.2.degree))) :=
  ⟨fun X => ModuliSimplex.sectionMul K X d' d, fun _ _ _ _ _ => rfl,
    fun X => ModuliSimplex.bijective_lift_sectionMul K X d' d⟩

end StatementNotions.OpenModuli.DetSystemSanity

end
