import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Binary
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Unary
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Functors that are universal in some of their variables

Functors of several variables that depend only on some of the variables, and are universal as
functors of these: cocontinuous linear functors out of the target are the functors of these
variables that are cocontinuous and linear in each.

## Main definitions and results

* `PrTensor.IsUniversalOf`: a functor is universal in given variables.
* `PrTensor.IsUniversalOf.prod`: a Deligne–Kelly product of functors of disjoint sets of variables.
-/

universe u

noncomputable section

open CategoryTheory FactorizationHomology.Bridge

namespace PrTensor

open ComparisonTheorems.TCPresentation (evalPair isEquivalence_eval isEquivalence_evalPair
  single_comp_evalPair_fst single_comp_evalPair_snd)

variable {k : Type u} [Field k] {I : Type} [DecidableEq I] {C : I → Pr.{u, u, u + 1} k}
  {D D₁ D₂ : Pr.{u, u, u + 1} k}

/-- The functor `F` of several variables *depends only on the variables in `A`*, and it is universal
as a functor of these. -/
def IsUniversalOf (A : I → Prop) (F : (∀ i, (C i).carrier) ⥤ D.carrier) : Prop :=
  ∃ G : (∀ i : {i // A i}, (C i.1).carrier) ⥤ D.carrier,
    IsUniversal (piTests fun i : {i // A i} => idTests (C i.1)) (idTests D) G ∧
      F = Pi.comap (fun i => (C i).carrier) Subtype.val ⋙ G

/-- The set of variables can be described in another way. -/
theorem IsUniversalOf.congr {A B : I → Prop} (h : ∀ i, A i ↔ B i)
    {F : (∀ i, (C i).carrier) ⥤ D.carrier} (hF : IsUniversalOf A F) : IsUniversalOf B F := by
  obtain rfl : A = B := funext fun i => propext (h i)
  exact hF

/-- An object that generates a category freely is a universal functor of no variables. -/
theorem isUniversalOf_const {A : I → Prop} (hA : ∀ i, ¬ A i) {d : D.carrier}
    (hd : BraidedDualizability.TensModel.IsFreeOn k d) :
    IsUniversalOf A ((Functor.const (∀ i, (C i).carrier)).obj d) := by
  have : IsEmpty {i // A i} := ⟨fun i => hA i.1 i.2⟩
  refine ⟨(Functor.const _).obj d, ⟨fun _ => isTested_pi_iff.2 isEmptyElim,
    fun {E G G'} hG hG' => ?_, fun {E F} _ => ?_⟩, rfl⟩
  · have h := hd.app_bijective E.carrier G G' (isTested_id_iff.1 hG) (isTested_id_iff.1 hG')
    refine ⟨fun η θ e => h.1 (congr_app e isEmptyElim), fun θ => ?_⟩
    obtain ⟨η, hη⟩ := h.2 (θ.app isEmptyElim)
    exact ⟨η, NatTrans.ext (funext fun x => by
      obtain rfl : x = isEmptyElim := Subsingleton.elim _ _
      exact hη)⟩
  · obtain ⟨G, hG, ⟨i⟩⟩ := hd.exists_obj_iso E.carrier (F.obj isEmptyElim)
    refine ⟨G, isTested_id_iff.2 hG, ⟨NatIso.ofComponents (fun x =>
      i ≪≫ eqToIso (congrArg F.obj (Subsingleton.elim _ x))) fun {x y} f => ?_⟩⟩
    obtain rfl := Subsingleton.elim x y
    obtain rfl : f = 𝟙 x := funext fun j => isEmptyElim j
    simp

/-- The projection to a variable is universal in this variable. -/
theorem isUniversalOf_eval (i : I) :
    IsUniversalOf (D := C i) (fun j => j = i) (Pi.eval (fun i => (C i).carrier) i) := by
  let F := Pi.eval (fun j : {j // j = i} => (C j.1).carrier) ⟨i, rfl⟩
  have h : ∀ j : {j // j = i}, j = ⟨i, rfl⟩ := fun j => Subtype.ext j.2
  have : F.IsEquivalence := isEquivalence_eval h
  refine ⟨F, IsUniversal.of_equivalence F.asEquivalence fun E G => ?_, rfl⟩
  have key (x : ∀ j : {j // j = i}, (C j.1).carrier) : single x ⟨i, rfl⟩ ⋙ F ⋙ G = G :=
    congrArg (· ⋙ G) (single_comp_eval_self x _)
  refine ⟨fun hG => isTested_pi_iff.2 fun j x => ?_, fun hG => ?_⟩
  · obtain rfl := h j
    exact (key x).symm ▸ hG
  · have := isTested_pi_iff.1 hG ⟨i, rfl⟩ fun j => (nonempty_carrier (C j.1)).some
    exact key _ ▸ this

/-- The two members of a family with two members. -/
abbrev two (D₁ D₂ : Pr.{u, u, u + 1} k) : Bool → Pr.{u, u, u + 1} k
  | true => D₁
  | false => D₂

/-- The pair of the two members of a family is universal. -/
theorem isUniversal_evalPair : IsUniversal (piTests fun b => idTests (two D₁ D₂ b))
    (prodTests (idTests D₁) (idTests D₂))
    (evalPair (fun b => (two D₁ D₂ b).carrier) true false) := by
  let F := evalPair (fun b => (two D₁ D₂ b).carrier) true false
  have : F.IsEquivalence := isEquivalence_evalPair (by decide) (by decide)
  refine IsUniversal.of_equivalence F.asEquivalence fun E G => ?_
  have h₁ (x : ∀ b, (two D₁ D₂ b).carrier) :
      single x true ⋙ F ⋙ G = Prod.sectL D₁.carrier (x false) ⋙ G :=
    congrArg (· ⋙ G) (single_comp_evalPair_fst (by decide) x)
  have h₂ (x : ∀ b, (two D₁ D₂ b).carrier) :
      single x false ⋙ F ⋙ G = Prod.sectR (x true) D₂.carrier ⋙ G :=
    congrArg (· ⋙ G) (single_comp_evalPair_snd (by decide) x)
  let pair (a : D₁.carrier) (b : D₂.carrier) : ∀ b, (two D₁ D₂ b).carrier
    | true => a
    | false => b
  rw [isTested_pi_iff, isTested_prod_iff]
  refine ⟨fun h b x => ?_, fun h => ⟨fun b => ?_, fun a => ?_⟩⟩
  · cases b
    · exact (h₂ x).symm ▸ h.2 _
    · exact (h₁ x).symm ▸ h.1 _
  · exact h₁ (pair (nonempty_carrier D₁).some b) ▸ h true _
  · exact h₂ (pair a (nonempty_carrier D₂).some) ▸ h false _

/-- A Deligne–Kelly product, applied to functors that are universal in disjoint sets of variables,
is universal in all of these. -/
theorem IsUniversalOf.prod [Finite I] {A₁ A₂ A : I → Prop} (hA : ∀ i, A i ↔ A₁ i ∨ A₂ i)
    (hA' : ∀ i, A₁ i → ¬ A₂ i) {F₁ : (∀ i, (C i).carrier) ⥤ D₁.carrier} (h₁ : IsUniversalOf A₁ F₁)
    {F₂ : (∀ i, (C i).carrier) ⥤ D₂.carrier} (h₂ : IsUniversalOf A₂ F₂)
    {T : D₁.carrier ⥤ D₂.carrier ⥤ D.carrier} (hT : Canon.IsDeligneKellyProduct k T) :
    IsUniversalOf A (F₁.prod' F₂ ⋙ Functor.uncurry.obj T) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  let B : Bool → I → Prop := fun b => cond b A₁ A₂
  have hB : ∀ b i, B b i → A i := fun b i h => by
    cases b
    · exact (hA i).2 (.inr h)
    · exact (hA i).2 (.inl h)
  let ι : ∀ b, {i // B b i} → {i // A i} := fun b i => ⟨i.1, hB b i.1 i.2⟩
  let G : ∀ b, (∀ i : {i // B b i}, (C i.1).carrier) ⥤ (two D₁ D₂ b).carrier
    | true => G₁
    | false => G₂
  have hG : ∀ b, IsUniversal (piTests fun i : {i // B b i} => idTests (C i.1))
      (idTests (two D₁ D₂ b)) (G b) := fun b => by
    cases b
    · exact hG₂
    · exact hG₁
  have hι : Function.Bijective fun p : Σ b, {i // B b i} => ι p.1 p.2 := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨b, i, hi⟩ ⟨b', i', hi'⟩ h
      obtain rfl : i = i' := congrArg (fun i : {i // A i} => i.1) h
      cases b <;> cases b'
      · rfl
      · exact absurd hi (hA' i hi')
      · exact absurd hi' (hA' i hi)
      · rfl
    · obtain ⟨i, hi⟩ := i
      rcases (hA i).1 hi with h | h
      · exact ⟨⟨true, i, h⟩, rfl⟩
      · exact ⟨⟨false, i, h⟩, rfl⟩
  refine ⟨_, ((IsUniversal.substitution (C := fun i : {i // A i} => C i.1) ι hι (T := G) hG).comp
    isUniversal_evalPair).comp (isUniversal_uncurry hT.isCocontinuousBilinear fun E =>
      BraidedDualizability.isEquivalence_postcomp hT E.carrier), rfl⟩

end PrTensor
