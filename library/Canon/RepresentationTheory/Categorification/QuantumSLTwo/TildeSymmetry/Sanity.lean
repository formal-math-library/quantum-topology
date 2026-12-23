import Canon.RepresentationTheory.Categorification.QuantumSLTwo.TildeSymmetry

universe w v u

open CategoryTheory Bicategory

namespace KhovanovLauda.Generators

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two adjunctions `f ⊣ g` with the same unit and the same counit are equal. -/
theorem adjunction_ext {a b : B} {f : a ⟶ b} {g : b ⟶ a} {adj adj' : f ⊣ g}
    (hu : adj.unit = adj'.unit) (hc : adj.counit = adj'.counit) : adj = adj' := by
  cases adj
  cases adj'
  dsimp only at hu hc
  subst hu hc
  rfl

/-- The realisation at one object `X` with `E n = F n = 𝟙 X`, cups and caps the right
unitor of `𝟙 X` (the unit and counit of `Adjunction.id X`), dots `a` on `E` and `b` on `F`, and
crossings `c` on `EE` and `d` on `FF`. For `a ≠ b` it is not dot-cyclic. -/
abbrev trivialModel (X : B) (a b : 𝟙 X ⟶ 𝟙 X) (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X) :
    Generators B where
  obj _ := X
  E _ := 𝟙 X
  F _ := 𝟙 X
  dot _ := a
  dotF _ := b
  cross _ := c
  crossF _ := d
  cupEF _ := (ρ_ _).inv
  capFE _ := (ρ_ _).hom
  cupFE _ := (ρ_ _).inv
  capEF _ := (ρ_ _).hom

/-- The trivial realisation is biadjoint, through `Adjunction.id X` on both sides. -/
theorem trivialModel_biadjoint (X : B) (a b : 𝟙 X ⟶ 𝟙 X)
    (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X) : (trivialModel X a b c d).Biadjoint :=
  fun _ => ⟨⟨Adjunction.id X, rfl, rfl⟩, Adjunction.id X, rfl, rfl⟩

/-- On the trivial realisation the chosen adjunction `E ⊣ F` is `Adjunction.id X`. -/
theorem adjEF_trivialModel (X : B) (a b : 𝟙 X ⟶ 𝟙 X) (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X)
    (n : ℤ) : adjEF (trivialModel_biadjoint X a b c d) n = Adjunction.id X :=
  adjunction_ext (trivialModel_biadjoint X a b c d n).1.choose_spec.1
    (trivialModel_biadjoint X a b c d n).1.choose_spec.2

/-- `τ̃` sends the dot `z_n` on `E1_n` to its right mate on `1_nF1_{n+2}`: `z_n` rotated by the
cup `1_n ⇒ FE1_n` and the cap `EF1_{n+2} ⇒ 1_{n+2}` of `E ⊣ F`, not by those of `F ⊣ E`.
Catalogue: qt-con-the-2-functor-tau-tilde-u-to-u-coop-via-right-adjoints-calcu. -/
theorem tauTilde_dot_unop {G : Generators B} (h : G.Biadjoint) (n : ℤ) :
    ((G.tauTilde h).dot n).unop.unop2 = (ρ_ _).inv ≫ G.F n ◁ G.cupEF n ≫
      G.F n ◁ G.dot n ▷ G.F n ≫ (α_ _ _ _).inv ≫ G.capFE n ▷ G.F n ≫ (λ_ _).hom := by
  rw [show ((G.tauTilde h).dot n).unop.unop2 =
      conjugateEquiv (adjEF h n) (adjEF h n) (G.dot n) from rfl, conjugateEquiv_apply',
    show (adjEF h n).unit = G.cupEF n from (h n).1.choose_spec.1,
    show (adjEF h n).counit = G.capFE n from (h n).1.choose_spec.2]

/-- On the trivial realisation with dot `a` and `ẑ = b`, `τ̃` sends the dot to `a`, its
mate, and not to `b`.
Catalogue: qt-con-the-2-functor-tau-tilde-u-to-u-coop-via-right-adjoints-calcu. -/
theorem tauTilde_trivialModel_dot (X : B) (a b : 𝟙 X ⟶ 𝟙 X)
    (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X) :
    (((trivialModel X a b c d).tauTilde (trivialModel_biadjoint X a b c d)).dot 0).unop.unop2 =
      a := by
  rw [tauTilde_dot_unop]
  dsimp only [trivialModel]
  bicategory

/-- On the trivial realisation with crossings `c` on `EE` and `d` on `FF`, `τ̃` sends the
crossing `U_0` to `c`, its mate under `EE ⊣ FF`, and not to `d`.
Catalogue: qt-con-the-2-functor-tau-tilde-u-to-u-coop-via-right-adjoints-calcu. -/
theorem tauTilde_trivialModel_cross (X : B) (a b : 𝟙 X ⟶ 𝟙 X)
    (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X) :
    (((trivialModel X a b c d).tauTilde (trivialModel_biadjoint X a b c d)).cross 0).unop.unop2 =
      c := by
  change conjugateEquiv
      ((adjEF (trivialModel_biadjoint X a b c d) 0).comp
        (adjEF (trivialModel_biadjoint X a b c d) (0 + 2)))
      ((adjEF (trivialModel_biadjoint X a b c d) 0).comp
        (adjEF (trivialModel_biadjoint X a b c d) (0 + 2))) c = c
  simp only [adjEF_trivialModel]
  rw [conjugateEquiv_apply', Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.comp_counit]
  dsimp only [trivialModel, Bicategory.Adjunction.compUnit, Bicategory.Adjunction.compCounit,
    Bicategory.Adjunction.id]
  bicategory

/-- `τ̃⁻¹` sends the dot `z_n` on `E1_n` to its left mate on `1_nF1_{n+2}`: `z_n` rotated by the
cup `1_{n+2} ⇒ EF1_{n+2}` and the cap `FE1_n ⇒ 1_n` of `F ⊣ E`, not by those of `E ⊣ F`.
Catalogue: qt-con-the-inverse-2-functor-tau-tilde-1-u-to-u-coop-via-left-adjoi. -/
theorem tauTildeInv_dot_unop {G : Generators B} (h : G.Biadjoint) (n : ℤ) :
    ((G.tauTildeInv h).dot n).unop.unop2 = (λ_ _).inv ≫ G.cupFE n ▷ G.F n ≫ (α_ _ _ _).hom ≫
      G.F n ◁ G.dot n ▷ G.F n ≫ G.F n ◁ G.capEF n ≫ (ρ_ _).hom := by
  rw [show ((G.tauTildeInv h).dot n).unop.unop2 =
      (conjugateEquiv (adjFE h n) (adjFE h n)).symm (G.dot n) from rfl,
    conjugateEquiv_symm_apply',
    show (adjFE h n).unit = G.cupFE n from (h n).2.choose_spec.1,
    show (adjFE h n).counit = G.capEF n from (h n).2.choose_spec.2]

/-- On the trivial realisation with dot `a` and `ẑ = b`, `τ̃⁻¹` sends the dot to `a`,
its left mate, and not to `b`.
Catalogue: qt-con-the-inverse-2-functor-tau-tilde-1-u-to-u-coop-via-left-adjoi. -/
theorem tauTildeInv_trivialModel_dot (X : B) (a b : 𝟙 X ⟶ 𝟙 X)
    (c d : 𝟙 X ≫ 𝟙 X ⟶ 𝟙 X ≫ 𝟙 X) :
    (((trivialModel X a b c d).tauTildeInv
      (trivialModel_biadjoint X a b c d)).dot 0).unop.unop2 = a := by
  rw [tauTildeInv_dot_unop]
  dsimp only [trivialModel]
  bicategory

/-- Agreement of `ω̃` with KL III (3.43) at `sl₂`: on letters `E1_n ↦ 1_{-n-2}F1_{-n}` and
`F1_{n+2} ↦ 1_{-n}E1_{-n-2}` (orientation inverted, `λ ↦ -λ`), so `ω̃ ∘ ω̃` is the identity on
weights; the shift `{t}` of every summand is kept; both `ii`-crossings are rescaled by `-1`, dots
are not.
Catalogue: qt-con-the-2-functor-omega-tilde-u-to-u. -/
theorem omegaTilde_agreement :
    (∀ n : ℤ, HEq (Gen.omegaTilde (Gen.E n)) (Gen.F (-(n + 2)))) ∧
    (∀ n : ℤ, HEq (Gen.omegaTilde (Gen.F n)) (Gen.E (-(n + 2)))) ∧
    (∀ a : Weight, omegaPrefunctor.obj a = (@Neg.neg ℤ _ a : Weight)) ∧
    (∀ a : Weight, omegaPrefunctor.obj (omegaPrefunctor.obj a) = a) ∧
    (∀ {a b : Weight} (x : OneMorphism a b),
      List.map Prod.snd (OneMorphism.omegaTilde x) = List.map Prod.snd x) ∧
    (∀ n : ℤ,
      (TwoGen.omegaTilde (TwoGen.cross (Gen.E n) (Gen.E (n + 2)) (by omega))).1 = -1) ∧
    (∀ n : ℤ,
      (TwoGen.omegaTilde (TwoGen.cross (Gen.F (n + 2)) (Gen.F n) (by omega))).1 = -1) ∧
    (∀ {a b : Weight} (g : Gen a b), (TwoGen.omegaTilde (TwoGen.dot g)).1 = 1) := by
  refine ⟨fun n => ?_, fun n => ?_, fun _ => rfl, fun a => Int.neg_neg a,
    fun _ => List.map_map, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · dsimp only [Gen.omegaTilde]
    exact Quiver.homOfEq_heq _ _ _
  · dsimp only [Gen.omegaTilde]
    exact Quiver.homOfEq_heq _ _ _

/-- Agreement of `ψ̃` with KL III (3.44) at `sl₂`: `1_μE_i1_λ{t} ↦ 1_μE_i1_λ{-t}` (word and
weights kept, shift negated), `ψ̃ ∘ ψ̃ = id` on 1-morphisms; on 2-morphisms reflection across the
x-axis exchanges source and target, keeping dots and crossings and exchanging each cup with the
cap on the same word, with no rescaling.
Catalogue: qt-con-the-2-functor-psi-tilde-u-to-u-co. -/
theorem psiTilde_agreement :
    (∀ {a b : Weight} (w : Quiver.Path a b) (t : ℤ),
      OneMorphism.psiTilde ([(w, t)] : OneMorphism a b) = [(w, -t)]) ∧
    (∀ {a b : Weight} (x : OneMorphism a b), x.psiTilde.psiTilde = x) ∧
    (∀ {a b : Weight} (g : Gen a b), TwoGen.psiTilde (TwoGen.dot g) = TwoGen.dot g) ∧
    (∀ {a b c : Weight} (g : Gen a b) (g' : Gen b c) (h : @Ne ℤ a c),
      TwoGen.psiTilde (TwoGen.cross g g' h) = TwoGen.cross g g' h) ∧
    (∀ {a b : Weight} (g : Gen a b) (g' : Gen b a),
      TwoGen.psiTilde (TwoGen.cup g g') = TwoGen.cap g g' ∧
        TwoGen.psiTilde (TwoGen.cap g g') = TwoGen.cup g g') := by
  refine ⟨fun _ _ => rfl, fun {a b} x => ?_, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => ⟨rfl, rfl⟩⟩
  revert x
  show ∀ x : List (Quiver.Path a b × ℤ), OneMorphism.psiTilde (OneMorphism.psiTilde x) = x
  intro x
  simp only [OneMorphism.psiTilde, List.map_map, Function.comp_def, neg_neg, Prod.mk.eta,
    List.map_id']
  rfl

/-- `reverseWord` is contravariant for concatenation of words: the image of `p q` is the image
of `q` followed by the image of `p`.
Catalogue: qt-con-the-2-functor-sigma-tilde-u-to-u-op. -/
theorem reverseWord_comp_path (φ : Weight → Weight)
    (f : ∀ {a b : Weight}, Gen a b → Gen (φ b) (φ a)) {a b : Weight} (p : Quiver.Path a b) :
    ∀ {c : Weight} (q : Quiver.Path b c),
      reverseWord φ f (p.comp q) = (reverseWord φ f q).comp (reverseWord φ f p)
  | _, .nil => by
    rw [Quiver.Path.comp_nil]
    exact (Quiver.Path.nil_comp _).symm
  | _, .cons q g => by
    rw [Quiver.Path.comp_cons]
    show Quiver.Path.comp (.cons .nil (f g)) (reverseWord φ f (p.comp q)) =
      (Quiver.Path.comp (.cons .nil (f g)) (reverseWord φ f q)).comp (reverseWord φ f p)
    rw [reverseWord_comp_path φ f p q, Quiver.Path.comp_assoc]

/-- Agreement of `σ̃` with KL III §3.3.2 at `sl₂`: on letters `E1_n ↦ 1_{-n}E1_{-n-2}` and
`F1_{n+2} ↦ 1_{-n-2}F1_{-n}` (orientation kept, `λ ↦ -λ`, direction reversed); on words the
order of letters is reversed, `1_μE_{s1}⋯E_{sm}1_λ ↦ 1_{-λ}E_{sm}⋯E_{s1}1_{-μ}`; the shift `{t}` is
kept; both `ii`-crossings are rescaled by `-1` (their strands exchanged), dots are not; and
`σ̃ ∘ σ̃` is the identity on `1_4 E E 1_0{3}`.
Catalogue: qt-con-the-2-functor-sigma-tilde-u-to-u-op. -/
theorem sigmaTilde_agreement :
    (∀ n : ℤ, HEq (Gen.sigmaTilde (Gen.E n)) (Gen.E (-(n + 2)))) ∧
    (∀ n : ℤ, HEq (Gen.sigmaTilde (Gen.F n)) (Gen.F (-(n + 2)))) ∧
    (∀ {a b c : Weight} (p : Quiver.Path a b) (q : Quiver.Path b c),
      reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde (p.comp q) =
        (reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde q).comp
          (reverseWord (fun c => (@Neg.neg ℤ _ c)) Gen.sigmaTilde p)) ∧
    (∀ {a b : Weight} (x : OneMorphism a b),
      List.map Prod.snd (OneMorphism.sigmaTilde x) = List.map Prod.snd x) ∧
    (∀ n : ℤ,
      (TwoGen.sigmaTilde (TwoGen.cross (Gen.E n) (Gen.E (n + 2)) (by omega))).1 = -1) ∧
    (∀ n : ℤ,
      (TwoGen.sigmaTilde (TwoGen.cross (Gen.F (n + 2)) (Gen.F n) (by omega))).1 = -1) ∧
    (∀ {a b : Weight} (g : Gen a b), (TwoGen.sigmaTilde (TwoGen.dot g)).1 = 1) ∧
    OneMorphism.sigmaTilde (OneMorphism.sigmaTilde
      ([(.cons (.cons .nil (Gen.E 0)) (Gen.E (0 + 2)), 3)] :
        OneMorphism (0 : ℤ) (0 + 2 + 2 : ℤ))) =
      [(.cons (.cons .nil (Gen.E 0)) (Gen.E (0 + 2)), 3)] := by
  refine ⟨fun n => ?_, fun n => ?_, fun p q => reverseWord_comp_path _ _ p q,
    fun _ => List.map_map, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  · dsimp only [Gen.sigmaTilde]
    exact Quiver.homOfEq_heq _ _ _
  · dsimp only [Gen.sigmaTilde]
    exact Quiver.homOfEq_heq _ _ _

end KhovanovLauda.Generators
