import Canon.AlgebraicTopology.LoopSpace.Basic

universe u

open CategoryTheory unitInterval

namespace PointedTopCat

/-- The points of `X × I` collapsed in the reduced cone `CX = I ∧ X` (`I` based at `0`): those of
`X × {0} ∪ {x₀} × I`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.34.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6)
(reduced cone).
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 57).
See more: May, A concise course in algebraic topology, §11.2, unnumbered, proof of the Freudenthal
suspension theorem (p. 85).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.3.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6);
Schwede, Global homotopy theory, arXiv:1802.09382, Construction 3.1.31.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.1.5.
See more: May, A Concise Course in Algebraic Topology, Ch. 11 §2, proof of Freudenthal theorem; Ch. 8
§2; Malkiewich, Spectra and stable homotopy theory; Schwede, Global homotopy theory,
arXiv:1802.09382, Construction 3.1.31.
Catalogue: ht-def-reduced-cone. -/
def ReducedConeCollapsed {X : Type u} (x₀ : X) (p : X × I) : Prop :=
  p.1 = x₀ ∨ p.2 = 0

/-- The reduced cone functor `C`: `CX = I ∧ X = X × I / (X × {0} ∪ {x₀} × I)` with `I` based at
`0`, based at the cone point; `Cf [x, t] = [f x, t]`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.34.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6)
(reduced cone).
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 57).
See more: May, A concise course in algebraic topology, §11.2, unnumbered, proof of the Freudenthal
suspension theorem (p. 85).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.3.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6);
Schwede, Global homotopy theory, arXiv:1802.09382, Construction 3.1.31.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.1.5.
See more: May, A Concise Course in Algebraic Topology, Ch. 11 §2, proof of Freudenthal theorem; Ch. 8
§2; Malkiewich, Spectra and stable homotopy theory; Schwede, Global homotopy theory,
arXiv:1802.09382, Construction 3.1.31.
Catalogue: ht-def-reduced-cone. -/
def reducedCone : PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := of
    (Quot fun p q : X.right × I ↦ ReducedConeCollapsed X.pt p ∧ ReducedConeCollapsed X.pt q)
    (Quot.mk _ (X.pt, 0))
  map {X Y} f :=
    have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
    have h : ∀ p, ReducedConeCollapsed X.pt p →
        ReducedConeCollapsed Y.pt (f.right.hom p.1, p.2) :=
      fun p hp ↦ hp.imp (fun (e : p.1 = X.pt) ↦ show f.right.hom p.1 = Y.pt by rw [e, hf]) id
    Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map f.right.hom id) fun _ _ hpq ↦
        ⟨h _ hpq.1, h _ hpq.2⟩,
      continuous_quot_map _ (f.right.hom.continuous.prodMap continuous_id)⟩)
      (by
        ext ⟨⟩
        exact Quot.sound ⟨h (X.pt, 0) (.inl rfl), .inl rfl⟩)
  map_id _ := by ext q; induction q using Quot.ind; rfl
  map_comp _ _ := by ext q; induction q using Quot.ind; rfl

/-- The inclusion `X → CX`, `x ↦ [x, 1]`, of a based space as the base of its reduced cone.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.34.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6)
(reduced cone).
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 57).
See more: May, A concise course in algebraic topology, §11.2, unnumbered, proof of the Freudenthal
suspension theorem (p. 85).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.3.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6);
Schwede, Global homotopy theory, arXiv:1802.09382, Construction 3.1.31.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.1.5.
See more: May, A Concise Course in Algebraic Topology, Ch. 11 §2, proof of Freudenthal theorem; Ch. 8
§2; Malkiewich, Spectra and stable homotopy theory; Schwede, Global homotopy theory,
arXiv:1802.09382, Construction 3.1.31.
Catalogue: ht-def-reduced-cone. -/
def reducedConeIncl : 𝟭 PointedTopCat.{u} ⟶ reducedCone where
  app X := Under.homMk (TopCat.ofHom ⟨fun x ↦ Quot.mk _ (x, 1),
      continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩)
    (by
      ext ⟨⟩
      exact Quot.sound ⟨.inl rfl, .inl rfl⟩)
  naturality _ _ _ := by ext x; rfl

/-- The quotient map `CX → CX/X = SX`, `[x, t] ↦ [x, t]`, collapsing the base `X × {1}` of the
reduced cone onto the basepoint of the reduced suspension.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.34.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6)
(reduced cone).
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 57).
See more: May, A concise course in algebraic topology, §11.2, unnumbered, proof of the Freudenthal
suspension theorem (p. 85).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.3.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6);
Schwede, Global homotopy theory, arXiv:1802.09382, Construction 3.1.31.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 1.1.5.
See more: May, A Concise Course in Algebraic Topology, Ch. 11 §2, proof of Freudenthal theorem; Ch. 8
§2; Malkiewich, Spectra and stable homotopy theory; Schwede, Global homotopy theory,
arXiv:1802.09382, Construction 3.1.31.
Catalogue: ht-def-reduced-cone. -/
def reducedConeToSuspension : reducedCone.{u} ⟶ suspension where
  app X :=
    have h : ∀ p, ReducedConeCollapsed X.pt p → SuspensionCollapsed X.pt p :=
      fun _ hp ↦ hp.imp id .inl
    Under.homMk (TopCat.ofHom ⟨Quot.map id fun _ _ hpq ↦ ⟨h _ hpq.1, h _ hpq.2⟩,
      continuous_quot_map _ continuous_id⟩)
      (by
        ext ⟨⟩
        exact Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
  naturality _ _ _ := by ext q; induction q using Quot.ind; rfl

/-- The looping map on based homotopy classes, `ℓ_* : [X, Y]₀ → [SΩX, Y]₀`, precomposition with
the class of the looping map `ℓ : SΩX → X`, `[α, t] ↦ α(t)` (the counit of `Σ ⊣ Ω`); through the
adjunction, `[SΩX, Y]₀ = [ΩX, ΩY]₀` and `ℓ_*` takes a map to the induced map on loop spaces.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.3.
See more: Malkiewich, Spectra and stable homotopy theory, §1.2.2, based cone (after Remark 1.2.6);
Schwede, Global homotopy theory, arXiv:1802.09382, Construction 3.1.31.
Catalogue: ht-con-looping-map. -/
def loopingMap (X Y : PointedTopCat.{u}) (f : (⟨X⟩ : HomotopyCat.{u}) ⟶ ⟨Y⟩) :
    (⟨suspension.obj (loop.obj X)⟩ : HomotopyCat.{u}) ⟶ ⟨Y⟩ :=
  (Quotient.functor homotopic).map (suspensionLoopAdjunction.counit.app X) ≫ f

end PointedTopCat
