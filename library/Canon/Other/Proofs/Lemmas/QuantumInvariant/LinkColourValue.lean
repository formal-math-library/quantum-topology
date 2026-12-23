import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLinkInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour

/-!
# Values of framed links with coloured components

For a datum of finite type a framed link has one value in given colours, read from any braid of
which it is the labelled closure. The value follows isotopies, and a braid beside a curl, all
coloured alike, has the product of the two values.

## Main results

* `Canon.CartanDatum.IsLinkColourValue.unique`
* `Canon.CartanDatum.exists_isLinkColourValue`
* `Canon.CartanDatum.IsLinkColourValue.of_isIsotopicVia`
* `Canon.CartanDatum.exists_isLinkColourValue_mul`
-/

noncomputable section

namespace Canon

open LusztigSpecialisation (IsColouredInvariant WeylModule exists_isColouredInvariant_weylModule)

namespace BraidGroup

/-- An isotopy carries the labels of a closure along. -/
theorem IsLabelledClosure.of_isIsotopicVia {n : ℕ} {β : BraidGroup n} {F G : SpatialFramedLink}
    {f : Fin n → Fin F.numComponents} (h : β.IsLabelledClosure F f)
    {e : Fin F.numComponents ≃ Fin G.numComponents} (hFG : F.IsIsotopicVia G e) :
    β.IsLabelledClosure G (e ∘ f) := by
  obtain ⟨w, hw, L, hg, strand, e', hp, hl, hiso⟩ := h
  refine ⟨w, hw, L, hg, strand, e'.trans e, hp, ?_, hiso.trans hFG⟩
  convert hl using 1
  funext p
  simp

end BraidGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

/-- The value of a coloured braid does not depend on the names of the components. -/
theorem IsColourValue.rename {J J' : Type*} [Fintype J] [Fintype J'] (hD : D.IsFiniteType)
    {n : ℕ} {β : BraidGroup n} {f : Fin n → J} {C : J → Colour I ℂ} {x : ℂ}
    (h : D.IsColourValue ζ β f C x) (e : J ≃ J') :
    D.IsColourValue ζ β (e ∘ f) (C ∘ e.symm) x := by
  classical
  obtain ⟨⟨hs, hc⟩, value, hv, rfl⟩ := h
  refine ⟨⟨e.surjective.comp hs, fun p q => by simp [hc]⟩, fun g => value (g ∘ e), fun g hg => ?_,
    ?_⟩
  · obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ) β (e ∘ f)
      fun p => congrArg e ((hc _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
    have hge : (g ∘ e) ∈ Fintype.piFinset fun j => (C j).support := by
      simp only [Fintype.mem_piFinset] at hg ⊢
      intro j
      simpa using hg (e j)
    show IsColouredInvariant D _ _ _ β (e ∘ f) (value (g ∘ e))
    exact (IsColouredInvariant.eq_of_rename (g := g) hD e (hv _ hge) hy).symm ▸ hy
  · refine Finset.sum_nbij' (fun g => g ∘ e.symm) (fun g => g ∘ e) (fun g hg => ?_) (fun g hg => ?_)
      (fun g _ => by ext; simp) (fun g _ => by ext; simp) fun g _ => ?_
    · simp only [Fintype.mem_piFinset, Function.comp_apply] at hg ⊢
      exact fun j => hg (e.symm j)
    · simp only [Fintype.mem_piFinset, Function.comp_apply] at hg ⊢
      intro j
      simpa using hg (e j)
    · rw [← Equiv.prod_comp e.symm]
      simp [Function.comp_def]

/-- For a datum of finite type a link has at most one value, whichever braid it is read from. -/
theorem IsLinkColourValue.unique {F : SpatialFramedLink}
    {C : Fin F.numComponents → Colour I ℂ} {x y : ℂ}
    (hx : D.IsLinkColourValue ζ F C x) (hy : D.IsLinkColourValue ζ F C y) : x = y := by
  classical
  obtain ⟨hD, n, β, f, hl, -, value, hv, rfl⟩ := hx
  obtain ⟨-, m, γ, f', hl', -, value', hw, rfl⟩ := hy
  exact Finset.sum_congr rfl fun g hg =>
    congrArg _ ((hv g hg).eq_of_isLabelledClosure hD hl hl' (hw g hg))

/-- For a datum of finite type a labelled closed braid has a value in all colours. -/
theorem exists_isColourValue (hD : D.IsFiniteType) (ζ : ℂˣ) {F : SpatialFramedLink}
    (C : Fin F.numComponents → Colour I ℂ) {n : ℕ} {β : BraidGroup n}
    {f : Fin n → Fin F.numComponents} (hl : β.IsLabelledClosure F f) :
    ∃ x, D.IsColourValue ζ β f C x := by
  classical
  have h := fun g : Fin F.numComponents → I → ℕ =>
    exists_isColouredInvariant_weylModule (k := ℂ) g hD
      (hD.rMatrixRoot_pow ζ) β f fun p => (hl.apply_eq_iff _ p).2
        (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose value hvalue using h
  exact ⟨_, ⟨hl.surjective, hl.apply_eq_iff⟩, value, fun g _ => hvalue g, rfl⟩

/-- For a datum of finite type every framed link has a value in all colours. -/
theorem exists_isLinkColourValue (hD : D.IsFiniteType) (ζ : ℂˣ) (F : SpatialFramedLink)
    (C : Fin F.numComponents → Colour I ℂ) : ∃ x, D.IsLinkColourValue ζ F C x := by
  obtain ⟨n, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure F
  obtain ⟨x, hx⟩ := exists_isColourValue hD ζ C hl
  exact ⟨x, hD, n, β, f, hl, hx⟩

/-- An isotopy carries the value along. -/
theorem IsLinkColourValue.of_isIsotopicVia {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (hFG : F.IsIsotopicVia G e)
    {C : Fin F.numComponents → Colour I ℂ} {x : ℂ} (h : D.IsLinkColourValue ζ F C x) :
    D.IsLinkColourValue ζ G (C ∘ e.symm) x := by
  obtain ⟨hD, n, β, f, hl, hx⟩ := h
  exact ⟨hD, n, β, e ∘ f, hl.of_isIsotopicVia hFG, hx.rename hD e⟩

/-- With one colour on every component, isotopic framed links have the same value. -/
theorem IsLinkColourValue.of_isIsotopic {F G : SpatialFramedLink} (hFG : F.IsIsotopic G)
    {Ω : Colour I ℂ} {x : ℂ} (h : D.IsLinkColourValue ζ F (fun _ => Ω) x) :
    D.IsLinkColourValue ζ G (fun _ => Ω) x :=
  h.of_isIsotopicVia hFG.choose_spec

open BraidGroup in
/-- A braid beside a curl, everything in one colour, has the product of the two values. -/
theorem exists_isLinkColourValue_mul (hD : D.IsFiniteType) (ζ : ℂˣ) {A B : SpatialFramedLink}
    (hn : B.numComponents = A.numComponents + 1) {n : ℕ} {β : BraidGroup n}
    {f : Fin n → Fin A.numComponents} (hA : β.IsLabelledClosure A f) (o : Bool)
    {f' : Fin (n + 1 + 1) → Fin B.numComponents}
    (hB : (stabilization n.succ_pos (inclusion n.le_succ β) o).IsLabelledClosure B f')
    (Ω : Colour I ℂ) {u : ℂ}
    (hu : D.IsColourValue ζ (stabilization (n := 1) Nat.one_pos 1 o) (fun _ => ())
      (fun _ : Unit => Ω) u) :
    ∃ x, D.IsLinkColourValue ζ A (fun _ => Ω) x ∧
      D.IsLinkColourValue ζ B (fun _ => Ω) (x * u) := by
  classical
  obtain ⟨x, hx⟩ := exists_isColourValue hD ζ (fun _ => Ω) hA
  refine ⟨x, ⟨hD, n, β, f, hA, hx⟩, hD, _, _, f', hB, ?_⟩
  obtain ⟨-, vA, hvA, rfl⟩ := hx
  obtain ⟨-, vC, hvC, rfl⟩ := hu
  set β' := stabilization n.succ_pos (inclusion n.le_succ β) o
  -- the names of the two parts
  let lab : Fin (n + 1 + 1) → Option (Fin A.numComponents) :=
    Fin.snoc (Fin.snoc (some ∘ f) none) none
  have hlab : Function.Surjective lab := fun
    | none => ⟨Fin.last _, Fin.snoc_last _ _⟩
    | some a => ⟨(hA.surjective a).choose.castSucc.castSucc, by
        simp [lab, (hA.surjective a).choose_spec]⟩
  have hinv : ∀ p, lab (toPerm β' p) = lab p := by
    intro p
    have hσ : toPerm (cond o (σ (Fin.last n)) (σ (Fin.last n))⁻¹) =
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
      cases o
      · rw [cond_false, map_inv, toPerm_σ, Equiv.swap_inv]
        rfl
      · rw [cond_true, toPerm_σ]
        rfl
    simp only [β', stabilization, map_mul, Equiv.Perm.mul_apply]
    erw [hσ]
    rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last q with ⟨q, rfl⟩ | rfl
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => Fin.castSucc_ne_last q (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)]
        erw [toPerm_inclusion_castSucc _ (inclusion n.le_succ β)]
        rw [toPerm_inclusion_castSucc _ β]
        simp [lab, (hA.apply_eq_iff _ q).2 (Equiv.Perm.SameCycle.refl _ _).apply_left]
      · rw [Equiv.swap_apply_left]
        erw [toPerm_inclusion_last _ (inclusion n.le_succ β)]
        simp [lab]
    · rw [Equiv.swap_apply_right]
      erw [toPerm_inclusion_castSucc _ (inclusion n.le_succ β)]
      rw [toPerm_inclusion_last _ β]
      simp [lab]
  have hcyc : ∀ p q, f' p = f' q → lab p = lab q := fun p q h => by
    obtain ⟨i, -, rfl⟩ := ((hB.apply_eq_iff p q).1 h).exists_pow_eq'
    clear h
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  let ψ : Fin B.numComponents → Option (Fin A.numComponents) :=
    fun j => lab (Function.surjInv hB.surjective j)
  have hψ : ∀ p, ψ (f' p) = lab p := fun p => hcyc _ _ (Function.surjInv_eq hB.surjective _)
  have hψs : Function.Surjective ψ := fun j => let ⟨p, hp⟩ := hlab j; ⟨f' p, (hψ p).trans hp⟩
  let e := Equiv.ofBijective ψ ((Fintype.bijective_iff_surjective_and_card ψ).2
    ⟨hψs, by simp [hn]⟩)
  suffices key : D.IsColourValue ζ β' lab (fun _ => Ω)
      ((∑ g ∈ Fintype.piFinset fun _ : Fin A.numComponents => Ω.support,
          (∏ j, Ω (g j)) * vA g) *
        ∑ g ∈ Fintype.piFinset fun _ : Unit => Ω.support, (∏ j, Ω (g j)) * vC g) by
    have := key.rename hD e.symm
    have hf' : e.symm ∘ lab = f' := funext fun p => by
      rw [Function.comp_apply, Equiv.symm_apply_eq]
      exact (hψ p).symm
    rw [hf', Function.comp_def] at this
    convert this using 1
    congr! 1 <;> exact Finset.sum_congr (Finset.ext fun g => by simp) fun _ _ => rfl
  refine ⟨⟨hlab, fun p q => ?_⟩, fun g => vA (g ∘ some) * vC (fun _ => g none), fun g hg => ?_, ?_⟩
  · rw [← hψ p, ← hψ q, ← hB.apply_eq_iff]
    exact e.injective.eq_iff
  · obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ) β' lab hinv
    simp only [Fintype.mem_piFinset] at hg
    show IsColouredInvariant D _ _ _ β' lab (vA (g ∘ some) * vC fun _ => g none)
    exact IsColouredInvariant.eq_mul_of_splitCurl (g := g) hD (hD.rMatrixRoot_pow ζ)
      none o hz
      (hvA _ (by simpa using fun j => hg (some j)))
      (hvC _ (by simpa using hg none)) ▸ hz
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun g => fun i => i.elim (g.2 ()) g.1)
      (fun g => (g ∘ some, fun _ => g none)) ?_ ?_ (fun g _ => rfl)
      (fun g _ => funext fun i => by cases i <;> rfl) fun g _ => ?_
    · intro g hg
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      exact fun i => i.casesOn (hg.2 ()) fun j => hg.1 j
    · intro g hg
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      exact ⟨fun j => hg (some j), fun _ => hg none⟩
    · rw [Fintype.prod_option, Fintype.prod_unique (f := fun j : Unit => Ω (g.2 j))]
      show _ * _ * (_ * vC g.2) = Ω (g.2 ()) * (∏ j, Ω (g.1 j)) * (vA g.1 * vC g.2)
      ring

end CartanDatum

end Canon

end
