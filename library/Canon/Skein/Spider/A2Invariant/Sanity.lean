/-
Checks of the invariant tensors of A2 webs.
-/
import Canon.Skein.Spider.A2Invariant
import Canon.Lemmas.Skein.Spider.A2.Equivalence
import Canon.Lemmas.Skein.Spider.A2.Realization
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.WordIsoAppend
import Canon.QuantumGroup.GenericParameterFact
import Mathlib.Analysis.Complex.Basic

/-!
# The invariant tensors of A2 webs: values

The empty web gives the identity of the trivial module, a vertex a non-zero invariant, an arc of
either orientation contracts with the value of a cap to `[3]`, and the invariant is linear and
commutes with gluing a web to the boundary; some interpretation makes it a bijection on every web
space.  The invariants of three upward strands form a line,
spanned by the invariant of the source.
-/

namespace Skein.A2.InvariantSanity

open CategoryTheory MonoidalCategory QuantumGroup Skein PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The invariant of the empty web is the identity of the trivial module. -/
theorem invariant_empty (Φ : SpiderFunctor q) :
    Φ.invariant (s := []) (𝟙 (⟨[]⟩ : Spider q)) = 𝟙 _ := by
  unfold SpiderFunctor.invariant
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  simp [PlanarWebCategory.wordIso]
  exact (Functor.Monoidal.εIso Φ.functor).hom_inv_id

/-- A vertex has a non-zero invariant. -/
theorem invariant_vertex_ne_zero (Φ : SpiderFunctor q) (e : signature.Vertex) :
    Φ.invariant (s := signature.legs e) (PlanarWebCategory.vertex (relations q) e) ≠ 0 := by
  intro h
  refine Φ.map_vertex_ne_zero e ?_
  unfold SpiderFunctor.invariant at h
  have h' := congrArg (fun f => inv (Functor.LaxMonoidal.ε Φ.functor) ≫ f ≫
    inv (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (signature.legs e)).hom) h
  simpa using h'

/-- The invariant is linear in the element of the web space. -/
theorem invariant_smul (Φ : SpiderFunctor q) {s : List signature.Colour} (a : K)
    (w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩) : Φ.invariant (a • w) = a • Φ.invariant w := by
  unfold SpiderFunctor.invariant
  erw [Φ.functor.map_smul]
  simp

/-- Gluing a web to the boundary applies its image to the invariant. -/
theorem invariant_comp (Φ : SpiderFunctor q) {s t : List signature.Colour}
    (w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩) (f : (⟨s⟩ : Spider q) ⟶ ⟨t⟩) :
    Φ.invariant (w ≫ f) = Φ.invariant w ≫
      (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s).inv ≫ Φ.functor.map f ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso t).hom := by
  unfold SpiderFunctor.invariant
  erw [Functor.map_comp]
  simp

/-- The invariants of three copies of `V` form a line. -/
theorem finrank_invariants_three_up :
    Module.finrank K
      (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
        tensorWord (strandRep q) (signature.legs (1 : ℤˣ))) = 1 := by
  rw [Module.finrank_eq_nat_card_basis (Module.Basis.mk
      (A2Layers.linearIndependent_invariant q (signature.legs (1 : ℤˣ)))
      (A2Layers.span_invariant q _).ge),
    Nat.card_congr (Equiv.ofBijective _ A2Layers.pathOf_bijective), Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨[(true, 0), (true, 1), (true, 2)], rfl, ?_⟩⟩⟩
  · have key : ∀ π : A2Layers.WordPath (signature.legs (1 : ℤˣ)),
        π.1 = [(true, 0), (true, 1), (true, 2)] := by
      rintro ⟨π, hl, hf⟩
      obtain ⟨⟨x, i⟩, r, rfl, hx, hr⟩ := List.map_eq_cons_iff.1 hl
      obtain ⟨⟨y, j⟩, r, rfl, hy, hr⟩ := List.map_eq_cons_iff.1 hr
      obtain ⟨⟨z, k⟩, r, rfl, hz, hr⟩ := List.map_eq_cons_iff.1 hr
      obtain rfl := List.map_eq_nil_iff.1 hr
      obtain rfl : x = true := hx
      obtain rfl : y = true := hy
      obtain rfl : z = true := hz
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hf
      change 0 + A2Layers.weight (true, i) + A2Layers.weight (true, j) +
        A2Layers.weight (true, k) = 0 at h₄
      change [(true, i), (true, j), (true, k)] = _
      revert h₁ h₂ h₃ h₄
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    exact fun π π' => Subtype.ext ((key π).trans (key π').symm)
  · simp [A2Layers.Fits, A2Layers.weight, Prod.le_def]

/-- The invariant of a source spans the invariants of its three legs. -/
theorem invariant_vertex_spans (Φ : SpiderFunctor q) :
    ∀ φ : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
        tensorWord (strandRep q) (signature.legs (1 : ℤˣ)),
      ∃ a : K, a • Φ.invariant (s := signature.legs (1 : ℤˣ))
        (PlanarWebCategory.vertex (relations q) (1 : ℤˣ)) = φ :=
  (finrank_eq_one_iff_of_nonzero' _ (invariant_vertex_ne_zero Φ 1)).1 finrank_invariants_three_up

/-- Over `ℂ(q)` some interpretation gives the source a non-zero invariant. -/
theorem exists_invariant_vertex_ne_zero :
    ∃ Φ : SpiderFunctor (genericParameter ℂ),
      Φ.invariant (s := signature.legs (1 : ℤˣ))
        (PlanarWebCategory.vertex (relations (genericParameter ℂ)) (1 : ℤˣ)) ≠ 0 :=
  ⟨A2Layers.interpretation _, invariant_vertex_ne_zero _ _⟩

/-- For the interpretation by state sums the passage to invariant tensors is a bijection on every
web space, so no web space, of whatever dimension, loses anything. -/
theorem bijective_invariant_interpretation (s : List signature.Colour) :
    Function.Bijective fun w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩ =>
      (A2Layers.interpretation q).invariant w := by
  have h : (fun w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩ => (A2Layers.interpretation q).invariant w) =
      A2Layers.invariantEquiv q s ∘ A2Layers.mapLin q s :=
    funext fun w => (Category.assoc _ _ _).symm
  rw [h]
  exact (A2Layers.invariantEquiv q s).bijective.comp (A2Layers.bijective_mapLin q s)

/-- Over `ℂ(q)` some interpretation identifies every web space with the invariants of its word. -/
theorem exists_bijective_invariant :
    ∃ Φ : SpiderFunctor (genericParameter ℂ), ∀ s : List signature.Colour,
      Function.Bijective fun w : (⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨s⟩ => Φ.invariant w :=
  ⟨A2Layers.interpretation _, bijective_invariant_interpretation⟩

/-- The invariant of an arc with the left end `e`, contracted by the value of a cap, is the value
`[3]` of a loop, in both orientations. -/
theorem invariant_cup_pairing (Φ : SpiderFunctor q) (e : ℤˣ) :
    Φ.invariant (s := [e, -e]) (PlanarWebCategory.cup (relations q) e) ≫
        (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [e, -e]).inv ≫
          Φ.functor.map (PlanarWebCategory.cap (relations q) e) ≫
            Functor.OplaxMonoidal.η Φ.functor =
      qInt q 3 • 𝟙 _ := by
  have hd : PlanarWebCategory.DiagEq (relations q) [] []
      (layer K [] (.cup e) [] * layer K [] (.cap e) []) (qInt q 3 • 1) :=
    PlanarWebCategory.diagEq_of_rel
      (by simpa [relations, loopLayers, layerProd, layer] using Relation.loop (v := q) e)
      (PresentedBicategory.mul_mem_cells (PresentedBicategory.ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
        (PresentedBicategory.ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩))
      (Submodule.smul_mem _ _ (PresentedBicategory.one_mem_cells () _))
  have h : PlanarWebCategory.cup (relations q) e ≫ PlanarWebCategory.cap (relations q) e =
      qInt q 3 • 𝟙 (𝟙_ (Spider q)) :=
    hd.mk_eq.trans (PresentedBicategory.Hom₂.mk_smul _ (PresentedBicategory.one_mem_cells () _))
  unfold SpiderFunctor.invariant
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, h, Functor.map_smul,
    CategoryTheory.Functor.map_id]
  simp

/-- Over `ℂ(q)` some interpretation gives both arcs the loop value `[3]`. -/
theorem exists_invariant_cup_pairing :
    ∃ Φ : SpiderFunctor (genericParameter ℂ), ∀ e : ℤˣ,
      Φ.invariant (s := [e, -e]) (PlanarWebCategory.cup (relations (genericParameter ℂ)) e) ≫
          (PlanarWebCategory.wordIso Φ.functor Φ.strandIso [e, -e]).inv ≫
            Φ.functor.map (PlanarWebCategory.cap (relations (genericParameter ℂ)) e) ≫
              Functor.OplaxMonoidal.η Φ.functor =
        qInt (genericParameter ℂ) 3 • 𝟙 _ :=
  ⟨A2Layers.interpretation _, invariant_cup_pairing _⟩

/-- The passage to invariant tensors preserves join: two webs side by side give the tensor product
of their tensors, the left one first. -/
theorem invariant_join (Φ : SpiderFunctor q) {s t : List signature.Colour}
    (w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩) (w' : (⟨[]⟩ : Spider q) ⟶ ⟨t⟩) :
    Φ.invariant (s := s ++ t) (w ⊗ₘ w') =
      (λ_ (𝟙_ _)).inv ≫ (Φ.invariant w ⊗ₘ Φ.invariant w') ≫
        (tensorWordAppend (strandRep q) s t).hom := by
  unfold SpiderFunctor.invariant
  have hm : Φ.functor.map (X := 𝟙_ (Spider q)) (Y := ⟨s ++ t⟩) (w ⊗ₘ w') =
      Functor.OplaxMonoidal.δ Φ.functor (𝟙_ (Spider q)) (𝟙_ (Spider q)) ≫
        (Φ.functor.map (X := 𝟙_ (Spider q)) w ⊗ₘ Φ.functor.map (X := 𝟙_ (Spider q)) w') ≫
          Functor.LaxMonoidal.μ Φ.functor ⟨s⟩ ⟨t⟩ :=
    Functor.Monoidal.map_tensor Φ.functor w w'
  have he : Functor.LaxMonoidal.ε Φ.functor ≫
      Functor.OplaxMonoidal.δ Φ.functor (𝟙_ (Spider q)) (𝟙_ (Spider q)) =
        (λ_ (𝟙_ _)).inv ≫
          (Functor.LaxMonoidal.ε Φ.functor ⊗ₘ Functor.LaxMonoidal.ε Φ.functor) := by
    have h := Functor.LaxMonoidal.left_unitality Φ.functor (𝟙_ (Spider q))
    have h' : Φ.functor.map (λ_ (𝟙_ (Spider q))).hom = 𝟙 _ := Φ.functor.map_id _
    rw [← cancel_mono (Functor.LaxMonoidal.μ Φ.functor (𝟙_ (Spider q)) (𝟙_ (Spider q))),
      Category.assoc, Functor.Monoidal.δ_μ, Category.assoc]
    erw [Category.comp_id]
    rw [tensorHom_def', Category.assoc]
    erw [← Category.comp_id (Functor.LaxMonoidal.μ Φ.functor _ _), ← h', ← h, leftUnitor_naturality]
    simp
  erw [hm, Category.assoc, Category.assoc, reassoc_of% he,
    PlanarWebCategory.wordIso_append Φ.functor Φ.strandIso t s, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end

end Skein.A2.InvariantSanity
