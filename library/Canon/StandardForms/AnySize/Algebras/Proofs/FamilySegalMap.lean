import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyFull

/-!
# The Segal maps of families

The families over `⟨m⟩` restricted along the Segal morphisms give `m` families over `⟨1⟩`; this
functor is fully faithful, and an equivalence as soon as every tuple of chains extends to a family.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Family.segalSingles`: the tuple of restrictions.
* `StandardForms.AnySize.Algebras.Family.isEquivalence_segalSingles`: it is an equivalence when the
  chains at single labels are an essentially surjective functor.
* `StandardForms.AnySize.Algebras.Family.isEquivalence_familyFunctor_singletons`: the same for the
  functor on `Γ`.
-/

universe u

open CategoryTheory Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open Labels

variable (k : Type u) [Field k]

namespace Family

/-- The families over `⟨1⟩` below a family over `⟨m⟩`, one for every label. -/
def segalSingles (m p : ℕ) : Family k m p ⥤ (Fin m → Family k 1 p) :=
  Functor.pi' fun β => Family.pull OrderHom.id (SegalGamma.segalMorphism m β).hom.toFun
    (SegalGamma.segalMorphism m β).hom.map_point

/-- The single chain of a restriction along a Segal morphism is the chain of that label. -/
def segalSinglesEvalIso (m p : ℕ) :
    segalSingles k m p ⋙ Functor.pi (fun _ : Fin m => evalAt k (single (0 : Fin 1))) ≅
      singles k m p :=
  NatIso.pi' fun β =>
    (eqToIso (congrArg (evalAt k) (Labels.preimage_segalMorphism β)) :
      evalAt k (Labels.preimage _ (SegalGamma.segalMorphism m β).hom.map_point
        (single (0 : Fin 1))) ≅ evalAt k (single β))

instance (p : ℕ) : (evalAt k (m := 1) (p := p) (single (0 : Fin 1))).Faithful where
  map_injective {_ _} f g h :=
    hom_ext_single fun β => by
      obtain rfl := Fin.fin_one_eq_zero β
      exact h

instance (p : ℕ) : (evalAt k (m := 1) (p := p) (single (0 : Fin 1))).Full where
  map_surjective {F G} φ := by
    obtain ⟨f, hf⟩ := exists_hom (F := F) (G := G) fun β => (Fin.fin_one_eq_zero β).symm ▸ φ
    exact ⟨f, hf 0⟩

instance (m p : ℕ) :
    (Functor.pi (fun _ : Fin m => evalAt k (m := 1) (p := p) (single (0 : Fin 1)))).Faithful where
  map_injective h := funext fun β =>
    (evalAt k (single (0 : Fin 1))).map_injective (congrFun h β)

instance (m p : ℕ) :
    (Functor.pi (fun _ : Fin m => evalAt k (m := 1) (p := p) (single (0 : Fin 1)))).Full where
  map_surjective φ := ⟨fun β => (evalAt k _).preimage (φ β), funext fun _ =>
    (evalAt k _).map_preimage _⟩

instance (m p : ℕ) : (segalSingles k m p).Faithful :=
  Functor.Faithful.of_comp_iso (segalSinglesEvalIso k m p)

instance (m p : ℕ) : (segalSingles k m p).Full :=
  Functor.Full.of_comp_faithful_iso (segalSinglesEvalIso k m p)

/-- When every tuple of chains extends to a family, the restrictions along the Segal morphisms
form an equivalence. -/
theorem isEquivalence_segalSingles {m p : ℕ} (h : (singles k m p).EssSurj) :
    (segalSingles k m p).IsEquivalence := by
  have : (segalSingles k m p).EssSurj :=
    ⟨fun P => by
      let E := Functor.pi (fun _ : Fin m => evalAt k (m := 1) (p := p) (single (0 : Fin 1)))
      exact ⟨(singles k m p).objPreimage (E.obj P),
        ⟨E.preimageIso ((segalSinglesEvalIso k m p).app _ ≪≫
          (singles k m p).objObjPreimageIso (E.obj P))⟩⟩⟩
  exact {}

/-- The functor of families is, along the Segal morphisms, an equivalence onto the power, as soon
as every tuple of chains extends to a family. -/
theorem isEquivalence_familyFunctor_singletons (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (h : ∀ C : Fin m → Chain k p.unop.len,
      ∃ F : Family k m p.unop.len, ∀ β, Nonempty (F.chain (single β) ≅ C β)) :
    (Functor.pi' fun β : Fin m =>
      (((familyFunctor k).map (SegalGamma.segalMorphism m β)).app p).toFunctor).IsEquivalence := by
  refine isEquivalence_segalSingles k ⟨fun C => ?_⟩
  obtain ⟨F, e⟩ := h C
  exact ⟨F, ⟨Pi.isoMk fun β => (e β).some⟩⟩

end Family

end StandardForms.AnySize.Algebras
