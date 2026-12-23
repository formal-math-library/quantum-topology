import Canon.Other.Proofs.Lemmas.TQFT.Surface.CommutativeObject
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Isotopy
import Mathlib.Tactic.FinCases

/-!
# Morphisms of diffeomorphisms between at most three circles

Up to equivalence the cylinder of an orientation preserving diffeomorphism depends only on the
induced map of components, so between one, two or three circles it is a composite of exchanges.

## Main definitions

* `Canon.TQFT.IsDiffeoHom f`: `f` is the cylinder of a diffeomorphism.

## Main results

* `IsDiffeoHom.eq_id_circle`, `IsDiffeoHom.eq_id_or_braiding`, `IsDiffeoHom.eq_exchanges`.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- A morphism of bordisms is the cylinder of an orientation preserving diffeomorphism. -/
def IsDiffeoHom {d : ℕ} {X Y : Bord d} (f : X ⟶ Y) : Prop :=
  ∃ φ hφ, f = Bord.ofDiffeomorph φ hφ

namespace IsDiffeoHom

section General

variable {d : ℕ} {X Y Z X' Y' : Bord d}

/-- Identities are cylinders of diffeomorphisms. -/
theorem id (X : Bord d) : IsDiffeoHom (𝟙 X) :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, rfl⟩

/-- Identifications of objects are cylinders of diffeomorphisms. -/
theorem eqToHom (h : X = Y) : IsDiffeoHom (CategoryTheory.eqToHom h) := by
  subst h
  exact .id X

/-- Cylinders of diffeomorphisms compose. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsDiffeoHom f) (hg : IsDiffeoHom g) :
    IsDiffeoHom (f ≫ g) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  exact ⟨_, _, Bord.ofDiffeomorph_comp φ hφ ψ hψ⟩

/-- The disjoint union of two cylinders of diffeomorphisms is one. -/
theorem tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : IsDiffeoHom f) (hg : IsDiffeoHom g) :
    IsDiffeoHom (f ⊗ₘ g) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  exact ⟨_, _, Bord.sumHom_ofDiffeomorph φ hφ ψ hψ⟩

/-- Adding circles on the left. -/
theorem whiskerLeft (X : Bord d) {f : Y ⟶ Z} (hf : IsDiffeoHom f) : IsDiffeoHom (X ◁ f) :=
  (IsDiffeoHom.id X).tensorHom hf

/-- Adding circles on the right. -/
theorem whiskerRight {f : Y ⟶ Z} (hf : IsDiffeoHom f) (X : Bord d) : IsDiffeoHom (f ▷ X) :=
  hf.tensorHom (IsDiffeoHom.id X)

/-- The associator. -/
theorem associator_hom (X Y Z : Bord d) : IsDiffeoHom (α_ X Y Z).hom :=
  ⟨_, _, rfl⟩

/-- The inverse associator. -/
theorem associator_inv (X Y Z : Bord d) : IsDiffeoHom (α_ X Y Z).inv :=
  ⟨_, _, rfl⟩

/-- The left unitor. -/
theorem leftUnitor_hom (X : Bord d) : IsDiffeoHom (λ_ X).hom :=
  ⟨_, _, rfl⟩

/-- The inverse left unitor. -/
theorem leftUnitor_inv (X : Bord d) : IsDiffeoHom (λ_ X).inv :=
  ⟨_, _, rfl⟩

/-- The right unitor. -/
theorem rightUnitor_hom (X : Bord d) : IsDiffeoHom (ρ_ X).hom :=
  ⟨_, _, rfl⟩

/-- The inverse right unitor. -/
theorem rightUnitor_inv (X : Bord d) : IsDiffeoHom (ρ_ X).inv :=
  ⟨_, _, rfl⟩

/-- The exchange. -/
theorem braiding_hom (X Y : Bord d) : IsDiffeoHom (β_ X Y).hom :=
  ⟨_, _, rfl⟩

/-- The cylinder of a diffeomorphism is an isomorphism. -/
theorem isIso {f : X ⟶ Y} (hf : IsDiffeoHom f) : IsIso f := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  exact (Bord.isoOfDiffeomorph φ hφ).isIso_hom

/-- The inverse of the cylinder of a diffeomorphism is one. -/
theorem inv {f : X ⟶ Y} (hf : IsDiffeoHom f) [IsIso f] : IsDiffeoHom (CategoryTheory.inv f) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  exact ⟨φ.symm, hφ.symm_diffeomorph,
    IsIso.inv_eq_of_hom_inv_id (Bord.isoOfDiffeomorph φ hφ).hom_inv_id⟩

end General

/-- A diffeomorphism sends points with one index to points with one index, if the points of each
index form a connected set. -/
theorem index_apply_eq {M N ι κ : Type*} [TopologicalSpace M] [TopologicalSpace N] {p : M → ι}
    {q : N → κ} (hp : ∀ i, IsPreconnected (p ⁻¹' {i})) (hq : IsLocallyConstant q) {φ : M → N}
    (hφ : Continuous φ) {x y : M} (h : p x = p y) : q (φ x) = q (φ y) :=
  (hq.comp_continuous hφ).apply_eq_of_isPreconnected (hp (p x)) rfl h.symm

/-- Two diffeomorphisms with the same effect on indices have equivalent cylinders, if the points
of each index form a connected set. -/
theorem eq_of_index {X Y : Bord 1} {ι : Type*} {q : Y.manifold.carrier → ι}
    (hq' : ∀ i, IsPreconnected (q ⁻¹' {i}))
    {φ ψ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} (hφ) (hψ)
    (h : ∀ x, q (φ x) = q (ψ x)) : Bord.ofDiffeomorph φ hφ = Bord.ofDiffeomorph ψ hψ :=
  ofDiffeomorph_eq_of_connectedComponent hφ hψ fun x ↦ (connectedComponent_eq <|
    (hq' (q (φ x))).subset_connectedComponent (x := ψ x) (h x).symm rfl).symm

/-- The cylinder of a diffeomorphism of the circle is the identity. -/
theorem eq_id_circle {f : Bord.circle ⟶ Bord.circle} (hf : IsDiffeoHom f) : f = 𝟙 _ := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  exact eq_of_index (q := fun _ ↦ ())
    (fun _ ↦ by rw [preimage_const_of_mem (mem_singleton _)]; exact isPreconnected_univ) hφ _
    fun _ ↦ rfl

/-- The side of a point of two circles. -/
def sideOfTwo : (Bord.circle ⊗ Bord.circle).manifold.carrier → Bool :=
  Sum.elim (fun _ ↦ false) fun _ ↦ true

theorem isLocallyConstant_sideOfTwo : IsLocallyConstant sideOfTwo :=
  fun s ↦ isOpen_sum_iff.2 ⟨(IsLocallyConstant.const false) s, (IsLocallyConstant.const true) s⟩

theorem isPreconnected_sideOfTwo (b : Bool) : IsPreconnected (sideOfTwo ⁻¹' {b}) := by
  cases b
  · rw [show sideOfTwo ⁻¹' {false} = range Sum.inl by ext (x | x) <;> simp [sideOfTwo]]
    exact isPreconnected_range continuous_inl
  · rw [show sideOfTwo ⁻¹' {true} = range Sum.inr by ext (x | x) <;> simp [sideOfTwo]]
    exact isPreconnected_range continuous_inr

/-- The cylinder of a diffeomorphism of two circles is the identity or the exchange. -/
theorem eq_id_or_braiding {f : Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle}
    (hf : IsDiffeoHom f) : f = 𝟙 _ ∨ f = (β_ Bord.circle Bord.circle).hom := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  have hl : ∀ x, sideOfTwo (φ (Sum.inl x)) = sideOfTwo (φ (Sum.inl 1)) := fun x ↦
    index_apply_eq isPreconnected_sideOfTwo isLocallyConstant_sideOfTwo φ.continuous rfl
  have hr : ∀ x, sideOfTwo (φ (Sum.inr x)) = sideOfTwo (φ (Sum.inr 1)) := fun x ↦
    index_apply_eq isPreconnected_sideOfTwo isLocallyConstant_sideOfTwo φ.continuous rfl
  obtain ⟨x | x, hx⟩ := φ.surjective (Sum.inl (1 : Circle))
  · have h0 : sideOfTwo (φ (Sum.inl 1)) = false := (hl x).symm.trans (congrArg sideOfTwo hx)
    have h1 : sideOfTwo (φ (Sum.inr 1)) = true := by
      obtain ⟨y | y, hy⟩ := φ.surjective (Sum.inr (1 : Circle))
      · exact absurd (((hl y).trans h0).symm.trans (congrArg sideOfTwo hy)) Bool.false_ne_true
      · exact (hr y).symm.trans (congrArg sideOfTwo hy)
    refine Or.inl (eq_of_index isPreconnected_sideOfTwo hφ _
      (ψ := Diffeomorph.refl _ _ _) ?_)
    rintro (y | y)
    exacts [(hl y).trans h0, (hr y).trans h1]
  · have h1 : sideOfTwo (φ (Sum.inr 1)) = false := (hr x).symm.trans (congrArg sideOfTwo hx)
    have h0 : sideOfTwo (φ (Sum.inl 1)) = true := by
      obtain ⟨y | y, hy⟩ := φ.surjective (Sum.inr (1 : Circle))
      · exact (hl y).symm.trans (congrArg sideOfTwo hy)
      · exact absurd (((hr y).trans h1).symm.trans (congrArg sideOfTwo hy)) Bool.false_ne_true
    let c : (Bord.circle ⊗ Bord.circle).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (Bord.circle ⊗ Bord.circle).manifold.carrier := Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle
    have hc : IsOrientationPreserving (Bord.circle ⊗ Bord.circle).manifold.orientation
        (Bord.circle ⊗ Bord.circle).manifold.orientation c :=
      isOrientationPreserving_sumComm _ _ (n := ∞)
    refine Or.inr ((eq_of_index isPreconnected_sideOfTwo hφ (ψ := c) hc ?_).trans rfl)
    rintro (y | y)
    exacts [(hl y).trans h0, (hr y).trans h1]

/-- The position of a point of three circles. -/
def positionOfThree :
    (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier → Fin 3 :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)

/-- A point of each of three circles. -/
def pointOfThree : Fin 3 → (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier :=
  ![Sum.inl 1, Sum.inr (Sum.inl 1), Sum.inr (Sum.inr 1)]

theorem positionOfThree_point (i : Fin 3) : positionOfThree (pointOfThree i) = i := by
  fin_cases i <;> rfl

theorem isLocallyConstant_positionOfThree : IsLocallyConstant positionOfThree :=
  fun s ↦ isOpen_sum_iff.2 ⟨(IsLocallyConstant.const 0) s, isOpen_sum_iff.2
    ⟨(IsLocallyConstant.const 1) s, (IsLocallyConstant.const 2) s⟩⟩

theorem isPreconnected_positionOfThree (i : Fin 3) :
    IsPreconnected (positionOfThree ⁻¹' {i}) := by
  fin_cases i
  · rw [show positionOfThree ⁻¹' {_} = range Sum.inl by
      ext (x | x | x) <;>
        exact ⟨fun h ↦ (by first | exact ⟨x, rfl⟩ | simp [positionOfThree] at h),
          fun ⟨y, hy⟩ ↦ hy ▸ rfl⟩]
    exact isPreconnected_range continuous_inl
  · rw [show positionOfThree ⁻¹' {_} = range (Sum.inr ∘ Sum.inl) by
      ext (x | x | x) <;>
        exact ⟨fun h ↦ (by first | exact ⟨x, rfl⟩ | simp [positionOfThree] at h),
          fun ⟨y, hy⟩ ↦ hy ▸ rfl⟩]
    exact isPreconnected_range (continuous_inr.comp continuous_inl)
  · rw [show positionOfThree ⁻¹' {_} = range (Sum.inr ∘ Sum.inr) by
      ext (x | x | x) <;>
        exact ⟨fun h ↦ (by first | exact ⟨x, rfl⟩ | simp [positionOfThree] at h),
          fun ⟨y, hy⟩ ↦ hy ▸ rfl⟩]
    exact isPreconnected_range (continuous_inr.comp continuous_inr)

/-- The cylinder of a diffeomorphism of three circles is a composite of the two exchanges of
neighbours. -/
theorem eq_exchanges {f : Bord.circle ⊗ Bord.circle ⊗ Bord.circle ⟶
      Bord.circle ⊗ Bord.circle ⊗ Bord.circle} (hf : IsDiffeoHom f) :
    f = 𝟙 _ ∨ f = Bord.circle ◁ (β_ Bord.circle Bord.circle).hom ∨ f = exchangeFirst Bord.circle ∨
      f = (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ≫ exchangeFirst Bord.circle ∨
      f = exchangeFirst Bord.circle ≫ (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ∨
      f = (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ≫ exchangeFirst Bord.circle ≫
        (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  have hc : ∀ x, positionOfThree (φ x) = positionOfThree (φ (pointOfThree (positionOfThree x))) :=
    fun x ↦ index_apply_eq isPreconnected_positionOfThree isLocallyConstant_positionOfThree
      φ.continuous (positionOfThree_point _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Fin 3 → Fin 3, ∀ x, positionOfThree (φ x) = π (positionOfThree x) :=
    ⟨fun i ↦ positionOfThree (φ (pointOfThree i)), hc⟩
  have hinj : Injective π := Finite.injective_iff_surjective.2 fun i ↦ by
    obtain ⟨x, hx⟩ := φ.surjective (pointOfThree i)
    exact ⟨positionOfThree x, ((hπ x).symm.trans (congrArg positionOfThree hx)).trans
        (positionOfThree_point i)⟩
  have key : ∀ {g : Bord.circle ⊗ Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle ⊗
      Bord.circle} (ψ) (hψ), g = Bord.ofDiffeomorph ψ hψ →
      (∀ x, positionOfThree (ψ x) = π (positionOfThree x)) → Bord.ofDiffeomorph φ hφ = g :=
    fun ψ hψ hg h ↦ hg ▸ eq_of_index isPreconnected_positionOfThree hφ hψ fun x ↦ (hπ x).trans
        (h x).symm
  let s : (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).sumCongr (Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle)
  let t : (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (Bord.circle ⊗ Bord.circle ⊗ Bord.circle).manifold.carrier :=
    (Diffeomorph.sumAssoc (𝓡 1) Circle ∞ Circle Circle).symm.trans
      (((Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle).sumCongr
          (Diffeomorph.refl (𝓡 1) Circle ∞)).trans
        (Diffeomorph.sumAssoc (𝓡 1) Circle ∞ Circle Circle))
  obtain ⟨hs, es⟩ : ∃ hs, Bord.circle ◁ (β_ Bord.circle Bord.circle).hom = Bord.ofDiffeomorph s hs
      :=
    ⟨_, Bord.sumHom_ofDiffeomorph _ _ _ _⟩
  obtain ⟨ht, et⟩ : ∃ ht, exchangeFirst Bord.circle = Bord.ofDiffeomorph t ht :=
    ⟨_, (congrArg (CategoryStruct.comp _) ((congrArg (fun u ↦ CategoryStruct.comp u _)
      (Bord.sumHom_ofDiffeomorph _ _ _ _)).trans (Bord.ofDiffeomorph_comp _ _ _ _))).trans
        (Bord.ofDiffeomorph_comp _ _ _ _)⟩
  have est := (congrArg₂ CategoryStruct.comp es et).trans (Bord.ofDiffeomorph_comp s hs t ht)
  have ets := (congrArg₂ CategoryStruct.comp et es).trans (Bord.ofDiffeomorph_comp t ht s hs)
  have esets := (congrArg₂ CategoryStruct.comp es ets).trans (Bord.ofDiffeomorph_comp s hs _ _)
  have cases6 : ∀ p : Fin 3 → Fin 3, Injective p → p = ![0, 1, 2] ∨ p = ![0, 2, 1] ∨
      p = ![1, 0, 2] ∨ p = ![1, 2, 0] ∨ p = ![2, 0, 1] ∨ p = ![2, 1, 0] := by decide
  rcases cases6 π hinj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (key (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _) rfl
      (by rintro (x | x | x) <;> rfl))
  · exact .inr (.inl (key s hs es (by rintro (x | x | x) <;> rfl)))
  · exact .inr (.inr (.inl (key t ht et (by rintro (x | x | x) <;> rfl))))
  · exact .inr (.inr (.inr (.inl (key _ _ est (by rintro (x | x | x) <;> rfl)))))
  · exact .inr (.inr (.inr (.inr (.inl (key _ _ ets (by rintro (x | x | x) <;> rfl))))))
  · exact .inr (.inr (.inr (.inr (.inr (key _ _ esets (by rintro (x | x | x) <;> rfl))))))

end IsDiffeoHom

end Canon.TQFT
