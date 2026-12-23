/-
Making every triangle of every region extend by moves along disc edges.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.EdgeFaces
import Mathlib.Order.Lattice.Nat

/-!
# Distribution over the regions

If a move along an edge in just two triangles can repair one of them and spoil only the other,
then moves repair all triangles but one chosen in each region, those far from it in the graph of
disc edges first; if the last triangle of a region is good as soon as all others are, all are
good.

## Main results

* `HandleCalculus.exists_forall_of_steps`: the vertices of a graph away from its roots.
* `HandleCalculus.exists_forall_triangle_but_one`, `HandleCalculus.exists_forall_triangle`: the
  triangles of a simple polyhedron.
-/

noncomputable section

open Set Relation Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

/-- **Good off the roots.**  If every vertex of a finite set is joined through the set to a root,
moves along edges that mend one end and spoil only the other make every vertex good off the
roots. -/
theorem exists_forall_of_steps {T A : Type*} {R : T → T → Prop} {P : A → Prop}
    {Good : T → A → Prop} {s : Finset T} {roots : Set T}
    (hroot : ∀ t ∈ s, ∃ r ∈ roots, ReflTransGen (fun a b ↦ R a b ∧ a ∈ s) t r)
    (step : ∀ H, P H → ∀ a ∈ s, ∀ b, R a b → b ≠ a →
      ∃ H', P H' ∧ Good a H' ∧ ∀ t ∈ s, t ≠ a → t ≠ b → Good t H → Good t H')
    {H : A} (hH : P H) : ∃ H', P H' ∧ ∀ t ∈ s, t ∉ roots → Good t H' := by
  classical
  let reach : ℕ → T → Prop := fun n ↦
    n.rec (fun t ↦ t ∈ roots) fun _ prev t ↦ t ∈ s ∧ ∃ b, R t b ∧ prev b
  have hex : ∀ t ∈ s, ∃ n, reach n t := fun t ht ↦ by
    obtain ⟨r, hr, h⟩ := hroot t ht
    clear ht
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hr⟩
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hab.2, _, hab.1, hn⟩
  let D : T → ℕ := fun t ↦ sInf {n | reach n t}
  have hdown : ∀ t ∈ s, t ∉ roots → ∃ b, R t b ∧ D b < D t := fun t ht htr ↦ by
    have hmem : reach (D t) t := Nat.sInf_mem (hex t ht)
    obtain ⟨n, hn⟩ : ∃ n, D t = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ htr (by rw [h0] at hmem; exact hmem)
    rw [hn] at hmem
    obtain ⟨-, b, hb, hbn⟩ := hmem
    exact ⟨b, hb, hn ▸ Nat.lt_succ_of_le (Nat.sInf_le hbn)⟩
  suffices ∀ n, ∃ H', P H' ∧ ∀ t ∈ s, t ∉ roots → s.sup D + 1 ≤ D t + n → Good t H' by
    obtain ⟨H', hH', h⟩ := this (s.sup D + 1)
    exact ⟨H', hH', fun t ht htr ↦ h t ht htr (Nat.le_add_left _ _)⟩
  intro n
  induction n with
  | zero =>
    exact ⟨H, hH, fun t ht _ h ↦ absurd h (by have := Finset.le_sup (f := D) ht; omega)⟩
  | succ n ih =>
    obtain ⟨H₁, h₁, hgood⟩ := ih
    -- the next level, one vertex after another
    suffices ∀ A' ⊆ s, ∃ H', P H' ∧
        (∀ t ∈ s, t ∉ roots → s.sup D + 1 ≤ D t + n → Good t H') ∧
        ∀ t ∈ A', t ∉ roots → D t + n = s.sup D → Good t H' by
      obtain ⟨H', hH', ho, hA⟩ := this s subset_rfl
      refine ⟨H', hH', fun t ht htr h ↦ ?_⟩
      rcases (show s.sup D + 1 ≤ D t + n ∨ D t + n = s.sup D by omega) with h' | h'
      exacts [ho t ht htr h', hA t ht htr h']
    intro A'
    induction A' using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨H₁, h₁, hgood, fun t ht ↦ absurd ht (Finset.notMem_empty t)⟩
    | insert a A' ha ihA =>
      intro hsub
      obtain ⟨has, hAs⟩ := Finset.insert_subset_iff.1 hsub
      obtain ⟨H₂, h₂, ho, hA⟩ := ihA hAs
      by_cases hcase : a ∉ roots ∧ D a + n = s.sup D
      · obtain ⟨b, hab, hlt⟩ := hdown a has hcase.1
        obtain ⟨H₃, h₃, ha₃, hkeep⟩ :=
          step H₂ h₂ a has b hab fun h ↦ by rw [h] at hlt; omega
        refine ⟨H₃, h₃, fun t ht htr hD ↦ ?_, fun t ht htr hD ↦ ?_⟩
        · exact hkeep t ht (fun h ↦ by rw [h] at hD; omega) (fun h ↦ by rw [h] at hD; omega)
            (ho t ht htr hD)
        · rcases Finset.mem_insert.1 ht with rfl | htA
          · exact ha₃
          · by_cases hta : t = a
            · exact hta ▸ ha₃
            · exact hkeep t (hAs htA) hta (fun h ↦ by rw [h] at hD; omega) (hA t htA htr hD)
      · refine ⟨H₂, h₂, ho, fun t ht htr hD ↦ ?_⟩
        rcases Finset.mem_insert.1 ht with rfl | htA
        exacts [absurd ⟨htr, hD⟩ hcase, hA t htA htr hD]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {A : Type*}

open LineField in
/-- **All but one in each region.**  Moves along disc edges mend all triangles but at most one of
each region. -/
theorem exists_forall_triangle_but_one {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {X : Set E}
    (hfull : fullSet K X = X) (hX : IsClosedPLSimplePolyhedron X) {c : Finset E → E}
    (hc : IsCentreMap K c) {P : A → Prop} {Ext : Finset E → A → Prop} {H : A} (hH : P H)
    (hmove : ∀ H, P H → ∀ e σ σ', e ∈ (restrict K X).faces → e.card = 2 →
      σ ∈ (restrict K X).faces → σ.card = 3 → σ' ∈ (restrict K X).faces → σ'.card = 3 →
      σ ≠ σ' → e ⊆ σ → e ⊆ σ' →
      (∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') →
      ∃ H', P H' ∧ Ext σ H' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ¬ e ⊆ τ → Ext τ H → Ext τ H') :
    ∃ H', P H' ∧ ∀ σ ∈ (restrict K X).faces, σ.card = 3 → ¬ Ext σ H' →
      ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ → c τ ∈ regionAt X (c σ) → Ext τ H' := by
  classical
  set L := restrict K X
  have hL : L.faces.Finite := hK.subset fun s hs ↦ hs.1
  have hLs : L.space = X := space_restrict.trans hfull
  have hS : IsSpineComplex L := isSpineComplex hL (hLs.symm ▸ hX)
  let rel : Setoid (Finset E) :=
    ⟨Linked hS, ⟨fun _ ↦ .refl, fun h ↦ Linked.symm hS h, ReflTransGen.trans⟩⟩
  let rep : Finset E → Finset E := fun t ↦ (Quotient.mk rel t).out
  have hrep : ∀ t, Linked hS t (rep t) := fun t ↦
    Linked.symm hS (Quotient.exact (Quotient.out_eq (Quotient.mk rel t)))
  let s : Finset (Finset E) := hL.toFinset.filter fun t ↦ t.card = 3
  have hs : ∀ {t}, t ∈ s ↔ t ∈ L.faces ∧ t.card = 3 := by simp [s]
  obtain ⟨H', hH', hoff⟩ := exists_forall_of_steps (R := Beside hS) (P := P)
    (Good := fun t H ↦ Ext t H) (s := s) (roots := range rep)
    (fun t _ ↦ ⟨rep t, mem_range_self t, ReflTransGen.mono (fun _ _ hab ↦ ⟨hab, by
      obtain ⟨e, -, -, -, ha, -⟩ := hab
      exact hs.2 ((mem_trianglesAt _).1 ha).1⟩) _ _ (hrep t)⟩)
    (fun H hH a _ b hab hba ↦ by
      obtain ⟨e, he, hec, htwo, ha, hb⟩ := hab
      obtain ⟨⟨haf, ha3⟩, hea⟩ := (mem_trianglesAt _).1 ha
      obtain ⟨⟨hbf, hb3⟩, heb⟩ := (mem_trianglesAt _).1 hb
      have honly : ∀ τ ∈ L.faces, τ.card = 3 → e ⊆ τ → τ = a ∨ τ = b := fun τ hτ hτ3 heτ ↦ by
        have hmem : τ ∈ trianglesAt hS.finite e := (mem_trianglesAt _).2 ⟨⟨hτ, hτ3⟩, heτ⟩
        rwa [← Finset.eq_of_subset_of_card_le
          (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
          (by rw [htwo, Finset.card_pair hba.symm]), Finset.mem_insert, Finset.mem_singleton]
          at hmem
      obtain ⟨H', hH', hext, hkeep⟩ := hmove H hH e a b he hec haf ha3 hbf hb3 hba.symm hea heb honly
      refine ⟨H', hH', hext, fun t ht hta htb h ↦ ?_⟩
      obtain ⟨htf, ht3⟩ := hs.1 ht
      exact hkeep t htf ht3 (fun het ↦ (honly t htf ht3 het).elim hta htb) h) hH
  refine ⟨H', hH', fun σ hσ hσ3 hbad τ hτ hτ3 hne hmem ↦ ?_⟩
  have hroot : σ ∈ range rep := by_contra fun h ↦ hbad (hoff σ (hs.2 ⟨hσ, hσ3⟩) h)
  refine hoff τ (hs.2 ⟨hτ, hτ3⟩) fun hτr ↦ hne ?_
  -- two roots of one region are equal
  have hlink : Linked hS σ τ := by
    have hd : discPoints X = X \ singularSet hL := by
      have := discPoints_eq hL (L := L) (hLs.symm ▸ hX)
      rwa [hLs] at this
    have hns : ∀ {t}, t ∈ L.faces → t.card = 3 → c t ∉ singularSet hS.finite := fun ht ht3 ↦
      notMem_singularSet_of_mem_triangle hS ht ht3 (hc _ ht.1)
    rw [regionAt, hd, ← hLs, connectedComponentIn_diff_singularSet hS hσ hσ3
      ⟨openFace_subset_convexHull σ (hc σ hσ.1), hns hσ hσ3⟩] at hmem
    obtain ⟨u, hu, hzu, -⟩ := mem_iUnion₂.1 hmem
    obtain ⟨⟨huf, hu3⟩, hσu⟩ := mem_sheet.1 hu
    exact hσu.trans (linked_of_mem hS huf hu3 hτ hτ3 hzu
      (openFace_subset_convexHull τ (hc τ hτ.1)) (hns hτ hτ3))
  obtain ⟨t₁, rfl⟩ := hroot
  obtain ⟨t₂, rfl⟩ := hτr
  exact congrArg Quotient.out (Quotient.sound (show Linked hS t₂ t₁ from
    ((hrep t₁).trans (hlink.trans (Linked.symm hS (hrep t₂)))) |> Linked.symm hS))

/-- **All triangles.**  Moves along disc edges and the last triangle of each region. -/
theorem exists_forall_triangle {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {X : Set E}
    (hfull : fullSet K X = X) (hX : IsClosedPLSimplePolyhedron X) {c : Finset E → E}
    (hc : IsCentreMap K c) {P : A → Prop} {Ext : Finset E → A → Prop} {H : A} (hH : P H)
    (hmove : ∀ H, P H → ∀ e σ σ', e ∈ (restrict K X).faces → e.card = 2 →
      σ ∈ (restrict K X).faces → σ.card = 3 → σ' ∈ (restrict K X).faces → σ'.card = 3 →
      σ ≠ σ' → e ⊆ σ → e ⊆ σ' →
      (∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') →
      ∃ H', P H' ∧ Ext σ H' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ¬ e ⊆ τ → Ext τ H → Ext τ H')
    (hlast : ∀ H, P H → ∀ σ₀ ∈ (restrict K X).faces, σ₀.card = 3 →
      (∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ₀ → c τ ∈ regionAt X (c σ₀) → Ext τ H) →
      Ext σ₀ H) :
    ∃ H', P H' ∧ ∀ σ ∈ (restrict K X).faces, σ.card = 3 → Ext σ H' := by
  obtain ⟨H', hH', h⟩ := exists_forall_triangle_but_one hK hfull hX hc hH hmove
  exact ⟨H', hH', fun σ hσ hσ3 ↦
    by_contra fun hbad ↦ hbad (hlast H' hH' σ hσ hσ3 (h σ hσ hσ3 hbad))⟩

end HandleCalculus
