/-
The space of an extended surface subdivided at the centre of a simplex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.TriangleSplit
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Subdivision

/-!
# The space of a subdivided extended surface

When the centre of an edge between two triangles, or of a triangle, becomes a new vertex, the cell
decomposition changes by the split of an edge or of a triangle, so the space of the extended
surface stays the same.

## Main results

* `ShortProofs.TuraevViroExtended.nonempty_range_equiv_of_isCentredOrder`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet
open PreAbstractSimplicialComplex TuraevViro TuraevViro.Surfaces TuraevViro.Excision

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₁ : PreAbstractSimplicialComplex (Fin (n + 1))} {P₁ : Set (Fin 3 → Fin (n + 1))}
  {σ : Finset (Fin n)} (h : IsCentredOrder K P K₁ P₁ σ)
  {ι : Type} {v : ι → Fin n} (S : DiscClosure K P v)
  (S₁ : DiscClosure K₁ P₁ fun j => (v j).castSucc)

/-- Lifted pairs come from one pair. -/
theorem liftPair_injective {a b a' b' : Fin n} (hab : a ≠ b) (hab' : a' ≠ b')
    (h2 : 1 < σ.card) (he : liftPair σ (a, b) = liftPair σ (a', b')) : a = a' ∧ b = b' := by
  obtain ⟨h1, h3⟩ := Prod.ext_iff.1 he
  obtain rfl := Fin.castSucc_injective _ h1
  refine ⟨rfl, ?_⟩
  simp only [liftPair] at h3
  split_ifs at h3 with hs hs' hs'
  · have e : σ = {a, b} := Finset.eq_of_subset_of_card_le hs
      (Finset.card_le_two.trans (Nat.succ_le_of_lt h2))
    have := hs' (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hab.symm
  · exact absurd h3.symm (Fin.castSucc_ne_last _)
  · exact absurd h3 (Fin.castSucc_ne_last _)
  · exact Fin.castSucc_injective _ h3

/-- Darts to the left of which lie triangles on different vertices have different 2-cells. -/
theorem face_ne_of_notMem {x y : K₁.Dart} {c c' z : Fin (n + 1)} (hP : IsTriangleOrder K₁ P₁)
    {w : ι → Fin (n + 1)} (S' : DiscClosure K₁ P₁ w)
    (hx : ![x.1.1, x.1.2, c] ∈ P₁) (hy : ![y.1.1, y.1.2, c'] ∈ P₁)
    (hz : z = x.1.1 ∨ z = x.1.2 ∨ z = c) (hz' : z ∉ ({y.1.1, y.1.2, c'} : Finset (Fin (n + 1)))) :
    S'.face x ≠ S'.face y := by
  obtain ⟨⟨t, ht, hts⟩, -⟩ := side_of_mem hP S' hx
  obtain ⟨⟨t', ht', hts'⟩, -⟩ := side_of_mem hP S' hy
  intro e
  rw [ht, ht'] at e
  obtain rfl := Sum.inl.inj e
  exact hz' (hts' ▸ hts ▸ by simpa using hz)

include h S in
/-- Every 2-cell of the subdivided surface has an old side. -/
theorem exists_face_lift (φ : K.Dart → K₁.Dart) (hφ : ∀ d, (φ d).1 = liftPair σ d.1)
    (f : K₁.OrdTriangle ⊕ ι) : ∃ d, S₁.face (φ d) = f := by
  rcases f with t | j
  · obtain ⟨a, b, c, hp, hc⟩ := h.cover _ t.2.2.2 (Finset.card_eq_three.2
      ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩)
    obtain ⟨hab, hac, hbc, hf⟩ := h.coherent.triangle a b c hp
    let d : K.Dart := ⟨(a, b), hab, (K.isRelLowerSet_faces hf).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
    have hns : ¬ σ ⊆ {a, b} := fun hs => by
      rcases hc with ⟨hns, -⟩ | ⟨-, hcσ, -⟩
      · exact hns (hs.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
      · have := hs hcσ
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e
        exacts [hac e.symm, hbc e.symm]
    have hd : (φ d).1 = (a.castSucc, b.castSucc) := by rw [hφ, liftPair, if_neg hns]
    obtain ⟨z, hz, hzt⟩ : ∃ z, ![(φ d).1.1, (φ d).1.2, z] ∈ P₁ ∧
        ({(φ d).1.1, (φ d).1.2, z} : Finset (Fin (n + 1))) = {t.1.1, t.1.2.1, t.1.2.2} := by
      rcases hc with ⟨hns', e⟩ | ⟨hs, hcσ, e⟩
      · exact ⟨c.castSucc, by rw [hd]; exact h.old a b c hp hns', by rw [hd]; exact e.symm⟩
      · exact ⟨Fin.last n, by rw [hd]; exact h.new a b c hp hs hcσ, by rw [hd]; exact e.symm⟩
    obtain ⟨⟨t', ht', hts⟩, -⟩ := side_of_mem h.isTriangleOrder S₁ hz
    exact ⟨d, by rw [ht', IsCoherent.ordTriangle_ext (hts.trans hzt)]⟩
  · obtain ⟨d₁, hd₁⟩ := h.exists_lift (S.discBase j)
    refine ⟨S.discBase j, ?_⟩
    rw [show φ (S.discBase j) = d₁ from Subtype.ext ((hφ _).trans hd₁.symm)]
    exact ((h.face_lift_inr_iff S S₁ hd₁ j).1).2 (S.face_discBase j)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

include h in
/-- **The subdivided extended surface has the space of the old one.** -/
theorem nonempty_range_equiv_of_isCentredOrder
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (Y : ι → Center C)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (LinearMap.range (S₁.projector k Y r) ≃ₗ[k] LinearMap.range (S.projector k Y r)) := by
  classical
  suffices hfix : Nonempty
      (fixedNets k S₁.toMap S₁.orientation S₁.base.1 (leftDualColours (S₁.colours Y)) ≃ₗ[k]
        fixedNets k S.toMap S.orientation S.base.1 (leftDualColours (S.colours Y))) by
    obtain ⟨e⟩ := hfix
    obtain ⟨e₁⟩ := nonempty_range_equiv_fixedNets k S₁.toMap S₁.orientation (S₁.colours Y) S₁.base
      hdim r
    obtain ⟨e₀⟩ := nonempty_range_equiv_fixedNets k S.toMap S.orientation (S.colours Y) S.base
      hdim r
    exact ⟨e₁.trans (e.trans e₀.symm)⟩
  have hT := h.isTriangleOrder
  choose φ hφ using h.exists_lift
  have hinj : Function.Injective φ := fun d d' e => Subtype.ext (by
    obtain ⟨h1, h2⟩ := liftPair_injective d.2.1 d'.2.1 h.two_le
      ((hφ d).symm.trans ((congrArg Subtype.val e).trans (hφ d')))
    exact Prod.ext h1 h2)
  have hliftEq : ∀ {x : K₁.Dart} {d : K.Dart}, x.1 = liftPair σ d.1 → x = φ d :=
    fun hx => Subtype.ext (hx.trans (hφ _).symm)
  have hY : ∀ d, leftDualColours (S₁.colours Y) (S₁.toMap.face (φ d)) =
      leftDualColours (S.colours Y) (S.toMap.face d) := fun d => by
    show leftDualColours (S₁.colours Y) (S₁.face (φ d)) = leftDualColours (S.colours Y) (S.face d)
    rcases hf : S.face d with t | j
    · rcases hf' : S₁.face (φ d) with t' | j
      · rfl
      · rw [((h.face_lift_inr_iff S S₁ (hφ d) j).1).1 hf'] at hf
        exact absurd hf (by simp)
    · rw [((h.face_lift_inr_iff S S₁ (hφ d) j).1).2 hf]
      rfl
  have hbase : ∀ d, leftDualColours (S.colours Y) (S.toMap.face d) ≠ none →
      S₁.base.1 (S₁.toMap.face (φ d)) = φ (S.base.1 (S.toMap.face d)) := fun d hd => by
    show S₁.base.1 (S₁.face (φ d)) = φ (S.base.1 (S.face d))
    rcases hf : S.face d with t | j
    · exact absurd (by show leftDualColours (S.colours Y) (S.face d) = none; rw [hf]; rfl) hd
    · rw [((h.face_lift_inr_iff S S₁ (hφ d) j).1).2 hf]
      exact (h.face_lift_inr_iff S S₁ (hφ (S.discBase j)) j).2 rfl
  have hnone : ∀ {x : K₁.Dart} {c : Fin (n + 1)}, ![x.1.1, x.1.2, c] ∈ P₁ →
      leftDualColours (S₁.colours Y) (S₁.toMap.face x) = none := fun {x} {c} hx => by
    obtain ⟨⟨t, ht, -⟩, -⟩ := side_of_mem hT S₁ hx
    show leftDualColours (S₁.colours Y) (S₁.face x) = none
    rw [ht]
    rfl
  -- a dart to or from the centre
  have hdart : ∀ {x y z : Fin n}, ![x, y, z] ∈ P → σ ⊆ {x, y, z} → z ∈ σ →
      ∀ a, a = x ∨ a = y → ∃ d : K₁.Dart, d.1 = (Fin.last n, a.castSucc) := fun hp hs hz a ha => by
    obtain ⟨-, -, -, hf⟩ := h.triangle _ _ _ (h.new _ _ _ hp hs hz)
    exact ⟨⟨(Fin.last n, a.castSucc), (Fin.castSucc_ne_last a).symm, (K₁.isRelLowerSet_faces hf).2
      (by rcases ha with rfl | rfl <;> simp [Finset.insert_subset_iff])
      (Finset.insert_nonempty _ _)⟩, rfl⟩
  -- a triangle on `σ`
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h.two_le
  have hle := h.coherent.card_le_three σ h.mem_faces
  have hsetσ : ∀ {x y z : Fin n}, ({x, y, z} : Finset (Fin n)) = {y, z, x} := fun {x y z} => by
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases hcard : σ.card = 3
  · -- a triangle is split
    obtain ⟨a, b, c, hσ, hp⟩ : ∃ a b c, σ = {a, b, c} ∧ ![a, b, c] ∈ P := by
      obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 hcard
      rcases h.coherent.positive a b c hab hac hbc (e ▸ h.mem_faces) with hp | hp
      · exact ⟨a, b, c, e, hp⟩
      · exact ⟨a, c, b, by rw [e, Finset.pair_comm], hp⟩
    obtain ⟨hab, hac, hbc, -⟩ := h.coherent.triangle a b c hp
    have hp1 := h.coherent.rotate _ _ _ hp
    have hp2 := h.coherent.rotate _ _ _ hp1
    have hs0 : σ ⊆ {a, b, c} := hσ.le
    have hs1 : σ ⊆ {b, c, a} := hsetσ ▸ hs0
    have hs2 : σ ⊆ {c, a, b} := hsetσ ▸ hs1
    have haσ : a ∈ σ := by simp [hσ]
    have hbσ : b ∈ σ := by simp [hσ]
    have hcσ : c ∈ σ := by simp [hσ]
    obtain ⟨sa, hsa⟩ := hdart hp hs0 hcσ a (Or.inl rfl)
    obtain ⟨sb, hsb⟩ := hdart hp1 hs1 haσ b (Or.inl rfl)
    obtain ⟨sc, hsc⟩ := hdart hp2 hs2 hbσ c (Or.inl rfl)
    have hns : ∀ d : K.Dart, ¬ σ ⊆ {d.1.1, d.1.2} := fun d hs => by
      have := Finset.card_le_card hs
      have := Finset.card_le_two (a := d.1.1) (b := d.1.2)
      omega
    have hφ' : ∀ d, (φ d).1 = (d.1.1.castSucc, d.1.2.castSucc) := fun d => by
      rw [hφ, liftPair, if_neg (hns d)]
    have hca : ![sa.1.1, sa.1.2, b.castSucc] ∈ P₁ := by
      rw [hsa]; exact h.rotate _ _ _ (h.rotate _ _ _ (h.new a b c hp hs0 hcσ))
    have hfa : ![sa.swap.1.1, sa.swap.1.2, c.castSucc] ∈ P₁ := by
      simp only [Dart.swap, hsa]
      exact h.rotate _ _ _ (h.new c a b hp2 hs2 hbσ)
    have hfb : ![sb.swap.1.1, sb.swap.1.2, a.castSucc] ∈ P₁ := by
      simp only [Dart.swap, hsb]
      exact h.rotate _ _ _ (h.new a b c hp hs0 hcσ)
    have hfc : ![sc.swap.1.1, sc.swap.1.2, b.castSucc] ∈ P₁ := by
      simp only [Dart.swap, hsc]
      exact h.rotate _ _ _ (h.new b c a hp1 hs1 haσ)
    refine IsTriangleSplit.nonempty_fixedNets_equiv k (φ := φ) (sa := sa) (sb := sb) (sc := sc) ?_
      hdim S.orientation S₁.orientation S.base S₁.base _ _ hY (hnone hca) (hnone hfb) hbase
    refine
      { injective := hinj
        range_eq := ?_
        ne := ⟨?_, ?_, ?_⟩
        rot_b := Subtype.ext ((h.rot_centre S₁ hp1 hs1 haσ hsb).trans hsc.symm)
        rot_c := Subtype.ext ((h.rot_centre S₁ hp2 hs2 hbσ hsc).trans hsa.symm)
        rot_a := Subtype.ext ((h.rot_centre S₁ hp hs0 hcσ hsa).trans hsb.symm)
        rot_apply := fun z => ?_
        flip_apply := fun z => Subtype.ext (by
          show ((φ z).swap).1 = _
          rw [hφ' (S.toMap.flip z)]
          simp only [Dart.swap, hφ']
          rfl)
        vert_ne := ⟨sa.2.1, ?_⟩
        face_ne := face_ne_of_notMem hT S₁ (z := b.castSucc) hca hfa (Or.inr (Or.inr rfl)) ?_
        face_b := face_ne_of_notMem hT S₁ (z := a.castSucc) hfb hfc (Or.inr (Or.inr rfl)) ?_
        face_c := ⟨face_ne_of_notMem hT S₁ (z := c.castSucc) hfc hca
            (Or.inl (by simp [DiscClosure.toMap, Dart.flip_apply, Dart.swap, hsc])) ?_,
          face_ne_of_notMem hT S₁ (z := b.castSucc) hfc hfa (Or.inr (Or.inr rfl)) ?_⟩
        exists_face := exists_face_lift h S S₁ φ hφ }
    · ext x
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      show x ∈ Set.range φ ↔
        x ≠ sa ∧ x ≠ sb ∧ x ≠ sc ∧ x ≠ sa.swap ∧ x ≠ sb.swap ∧ x ≠ sc.swap
      constructor
      · rintro ⟨d, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e' <;>
          have e'' := congrArg Subtype.val e' <;>
          simp [hφ', Dart.swap, hsa, hsb, hsc, Fin.castSucc_ne_last] at e''
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨⟨y, z⟩, hyz, hf⟩ := x
        have hmem : ∀ q : Fin n, {q.castSucc, Fin.last n} ∈ K₁.faces →
            q = a ∨ q = b ∨ q = c := fun q hq => by
          have hi := h.coherent.card_le_three _ (h.edge_new q hq)
          have hqσ : q ∈ σ := by
            by_contra hn
            rw [Finset.card_insert_of_notMem hn] at hi
            omega
          simpa [hσ] using hqσ
        rcases Fin.eq_castSucc_or_eq_last y with ⟨y, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last z with ⟨z, rfl⟩ | rfl
        · obtain ⟨hf', hns'⟩ := h.edge_old y z hf
          refine ⟨⟨(y, z), fun e' => hyz (congrArg Fin.castSucc (show y = z from e')), hf'⟩, ?_⟩
          exact (hliftEq (by rw [liftPair, if_neg hns'])).symm
        · rcases hmem y hf with rfl | rfl | rfl
          exacts [absurd (Subtype.ext (by simp [Dart.swap, hsa])) h4,
            absurd (Subtype.ext (by simp [Dart.swap, hsb])) h5,
            absurd (Subtype.ext (by simp [Dart.swap, hsc])) h6]
        · rcases hmem z (by rw [Finset.pair_comm]; exact hf) with rfl | rfl | rfl
          exacts [absurd (Subtype.ext hsa.symm) h1, absurd (Subtype.ext hsb.symm) h2,
            absurd (Subtype.ext hsc.symm) h3]
        · exact absurd rfl hyz
    · exact fun e' => hbc (by simpa [hsb, hsc] using congrArg (fun x : K₁.Dart => x.1.2) e')
    · exact fun e' => hab.symm (by simpa [hsa, hsb] using congrArg (fun x : K₁.Dart => x.1.2) e')
    · exact fun e' => hac.symm (by simpa [hsa, hsc] using congrArg (fun x : K₁.Dart => x.1.2) e')
    · show S₁.rot (φ z) = φ (S.rot z) ∨
        ((S₁.rot (φ z) = sa.swap ∨ S₁.rot (φ z) = sb.swap ∨ S₁.rot (φ z) = sc.swap) ∧
          S₁.rot (S₁.rot (φ z)) = φ (S.rot z))
      rcases h.rot_lift S S₁ (hφ z) with e' | ⟨e', e'', -⟩
      · exact Or.inl (hliftEq e')
      · refine Or.inr ⟨?_, hliftEq e''⟩
        have hf := (S₁.rot (φ z)).2.2
        rw [e'] at hf
        have hi := h.coherent.card_le_three _ (h.edge_new _ hf)
        have hzσ : z.1.1 ∈ σ := by
          by_contra hn
          rw [Finset.card_insert_of_notMem hn] at hi
          omega
        simp only [hσ, Finset.mem_insert, Finset.mem_singleton] at hzσ
        rcases hzσ with e3 | e3 | e3
        exacts [Or.inl (Subtype.ext (by rw [e', e3]; simp [Dart.swap, hsa])),
          Or.inr (Or.inl (Subtype.ext (by rw [e', e3]; simp [Dart.swap, hsb]))),
          Or.inr (Or.inr (Subtype.ext (by rw [e', e3]; simp [Dart.swap, hsc])))]
    · show (sb.swap).1.1 ≠ (sc.swap).1.1
      simpa [Dart.swap, hsb, hsc] using hbc
    all_goals simp [DiscClosure.toMap, Dart.flip_apply, Dart.swap, hsa, hsc,
      Fin.castSucc_ne_last, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · -- an edge is split
    have hσ : σ = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (by
        rw [Finset.card_pair hab]
        omega)).symm
    let du : K.Dart := ⟨(a, b), hab, hσ ▸ h.mem_faces⟩
    obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.inner du hσ)
    obtain ⟨c', hc'⟩ := Classical.not_forall_not.1
      (h.inner du.swap (hσ.trans (Finset.pair_comm a b)))
    change ![a, b, c] ∈ P at hc
    change ![b, a, c'] ∈ P at hc'
    obtain ⟨-, hac, hbc, -⟩ := h.coherent.triangle _ _ _ hc
    obtain ⟨-, hbc', hac', -⟩ := h.coherent.triangle _ _ _ hc'
    have hcc : c ≠ c' := fun e' => by
      subst e'
      exact h.coherent.asymm _ _ _ hc (h.coherent.rotate _ _ _ hc')
    have hsub : ∀ {x y z : Fin n}, a ∈ ({x, y, z} : Finset (Fin n)) →
        b ∈ ({x, y, z} : Finset (Fin n)) → σ ⊆ {x, y, z} := fun h1 h2 => by
      rw [hσ]
      exact Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)
    have hp_ca := h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hc)
    have hp_bc := h.coherent.rotate _ _ _ hc
    have hp_cb := h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hc')
    have hp_ac := h.coherent.rotate _ _ _ hc'
    have hsca : σ ⊆ {c, a, b} := hsub (by simp) (by simp)
    have hsbc : σ ⊆ {b, c, a} := hsub (by simp) (by simp)
    have hscb : σ ⊆ {c', b, a} := hsub (by simp) (by simp)
    have hsac : σ ⊆ {a, c', b} := hsub (by simp) (by simp)
    obtain ⟨p, hp⟩ := hdart hp_ca hsca hb c (Or.inl rfl)
    obtain ⟨q, hq⟩ := hdart hp_cb hscb ha c' (Or.inl rfl)
    have hu : (φ du).1 = (a.castSucc, Fin.last n) := by
      rw [hφ]
      exact Prod.ext rfl (if_pos hσ.le)
    have hu' : (φ du.swap).1 = (b.castSucc, Fin.last n) := by
      rw [hφ]
      exact Prod.ext rfl (if_pos (hσ.le.trans (Finset.pair_comm a b).le))
    have hpp : ![p.1.1, p.1.2, a.castSucc] ∈ P₁ := by
      rw [hp]; exact h.rotate _ _ _ (h.rotate _ _ _ (h.new c a b hp_ca hsca hb))
    have hpf : ![p.swap.1.1, p.swap.1.2, b.castSucc] ∈ P₁ := by
      simp only [Dart.swap, hp]
      exact h.rotate _ _ _ (h.new b c a hp_bc hsbc ha)
    have hqq : ![q.1.1, q.1.2, b.castSucc] ∈ P₁ := by
      rw [hq]; exact h.rotate _ _ _ (h.rotate _ _ _ (h.new c' b a hp_cb hscb ha))
    have hqf : ![q.swap.1.1, q.swap.1.2, a.castSucc] ∈ P₁ := by
      simp only [Dart.swap, hq]
      exact h.rotate _ _ _ (h.new a c' b hp_ac hsac hb)
    have hfu : (φ du).swap.1 = (Fin.last n, a.castSucc) := by simp [Dart.swap, hu]
    have hfu' : (φ du.swap).swap.1 = (Fin.last n, b.castSucc) := by
      show ((φ du.swap).1.2, (φ du.swap).1.1) = _
      rw [hu']
    refine IsEdgeSplit.nonempty_fixedNets_equiv k (φ := φ) (u := du) (p := p) (q := q) ?_
      hdim S.orientation S₁.orientation S.base S₁.base _ _ hY (hnone hpp) (hnone hqq) hbase
    refine
      { injective := hinj
        range_eq := ?_
        rot_fst := Subtype.ext ((h.rot_centre S₁ hp_ac hsac hb hfu).trans hq.symm)
        rot_q := Subtype.ext ((h.rot_centre S₁ hp_cb hscb ha hq).trans hfu'.symm)
        rot_snd := Subtype.ext ((h.rot_centre S₁ hp_bc hsbc ha hfu').trans hp.symm)
        rot_p := Subtype.ext ((h.rot_centre S₁ hp_ca hsca hb hp).trans hfu.symm)
        rot_apply := fun z => ?_
        flip_apply := fun z h1 h2 => Subtype.ext ?_
        vert_ne_p := p.2.1
        vert_ne_q := q.2.1
        face_ne_p := face_ne_of_notMem hT S₁ (z := a.castSucc) hpp hpf (Or.inr (Or.inr rfl)) ?_
        face_ne_q := face_ne_of_notMem hT S₁ (z := b.castSucc) hqq hqf (Or.inr (Or.inr rfl)) ?_
        face_q := ⟨face_ne_of_notMem hT S₁ (z := b.castSucc) hqq hpp (Or.inr (Or.inr rfl)) ?_,
          face_ne_of_notMem hT S₁ (z := c'.castSucc) hqq hpf (Or.inr (Or.inl (by rw [hq]))) ?_⟩
        exists_face := exists_face_lift h S S₁ φ hφ }
    · ext x
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      show x ∈ Set.range φ ↔
        x ≠ (φ du).swap ∧ x ≠ (φ du.swap).swap ∧ x ≠ p ∧ x ≠ q ∧ x ≠ p.swap ∧ x ≠ q.swap
      constructor
      · rintro ⟨d, rfl⟩
        have hd : (φ d).1.1 ≠ Fin.last n := by rw [hφ]; exact Fin.castSucc_ne_last _
        have hd' : (φ d).1.2 = Fin.last n → d.1.1 ∈ σ := fun e' => by
          rw [hφ, liftPair] at e'
          simp only at e'
          split_ifs at e' with hs
          · have := Finset.eq_of_subset_of_card_le hs
              (Finset.card_le_two.trans (Nat.succ_le_of_lt h.two_le))
            rw [this]
            exact Finset.mem_insert_self _ _
          · exact absurd e' (Fin.castSucc_ne_last _)
        refine ⟨?_, ?_, ?_, ?_, fun e' => ?_, fun e' => ?_⟩
        · exact fun e' => hd (by rw [e', hfu])
        · exact fun e' => hd (by rw [e', hfu'])
        · exact fun e' => hd (by rw [e', hp])
        · exact fun e' => hd (by rw [e', hq])
        · have := hd' (by rw [e']; simp [Dart.swap, hp])
          rw [show d.1.1 = c from Fin.castSucc_injective _
            ((congrArg Prod.fst (hφ d)).symm.trans (by rw [e']; simp [Dart.swap, hp])), hσ] at this
          simp [hac.symm, hbc.symm] at this
        · have := hd' (by rw [e']; simp [Dart.swap, hq])
          rw [show d.1.1 = c' from Fin.castSucc_injective _
            ((congrArg Prod.fst (hφ d)).symm.trans (by rw [e']; simp [Dart.swap, hq])), hσ] at this
          simp [hac'.symm, hbc'.symm] at this
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨⟨y, z⟩, hyz, hf⟩ := x
        have hmem : ∀ r : Fin n, {r.castSucc, Fin.last n} ∈ K₁.faces →
            r = a ∨ r = b ∨ r = c ∨ r = c' := fun r hr => by
          by_contra! hcon
          have hf' := h.edge_new r hr
          rw [hσ] at hf'
          have hf'' : ({a, b, r} : Finset (Fin n)) ∈ K.faces := by
            convert hf' using 1
            ext
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          rcases h.coherent.positive a b r hab hcon.1.symm hcon.2.1.symm hf'' with hr' | hr'
          · exact hcon.2.2.1 (h.coherent.unique _ _ _ _ hr' hc)
          · exact hcon.2.2.2 (h.coherent.unique _ _ _ _
              (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hr')) hc')
        rcases Fin.eq_castSucc_or_eq_last y with ⟨y, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last z with ⟨z, rfl⟩ | rfl
        · obtain ⟨hf', hns'⟩ := h.edge_old y z hf
          refine ⟨⟨(y, z), fun e' => hyz (congrArg Fin.castSucc (show y = z from e')), hf'⟩, ?_⟩
          exact (hliftEq (by rw [liftPair, if_neg hns'])).symm
        · rcases hmem y hf with rfl | rfl | rfl | rfl
          exacts [⟨du, Subtype.ext hu⟩, ⟨du.swap, Subtype.ext hu'⟩,
            absurd (Subtype.ext (by simp [Dart.swap, hp])) h5,
            absurd (Subtype.ext (by simp [Dart.swap, hq])) h6]
        · rcases hmem z (by rw [Finset.pair_comm]; exact hf) with rfl | rfl | rfl | rfl
          exacts [absurd (Subtype.ext hfu.symm) h1, absurd (Subtype.ext hfu'.symm) h2,
            absurd (Subtype.ext hp.symm) h3, absurd (Subtype.ext hq.symm) h4]
        · exact absurd rfl hyz
    · show S₁.rot (φ z) = φ (S.rot z) ∨
        (S₁.rot (φ z) = p.swap ∧ S₁.rot p.swap = φ (S.rot z)) ∨
        (S₁.rot (φ z) = q.swap ∧ S₁.rot q.swap = φ (S.rot z))
      rcases h.rot_lift S S₁ (hφ z) with e' | ⟨e', e'', hzσ⟩
      · exact Or.inl (hliftEq e')
      have hz1 : z.1.1 ∉ σ := hzσ.resolve_left hcard
      have hf := (S₁.rot (φ z)).2.2
      rw [e'] at hf
      have hcon : z.1.1 = c ∨ z.1.1 = c' := by
        have hf' := h.edge_new _ hf
        rw [hσ] at hf'
        rw [hσ] at hz1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1
        have hf'' : ({a, b, z.1.1} : Finset (Fin n)) ∈ K.faces := by
          convert hf' using 1
          ext
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rcases h.coherent.positive a b _ hab (Ne.symm hz1.1) (Ne.symm hz1.2) hf'' with hr' | hr'
        · exact Or.inl (h.coherent.unique _ _ _ _ hr' hc)
        · exact Or.inr (h.coherent.unique _ _ _ _
            (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hr')) hc')
      rcases hcon with e3 | e3
      · have hr : S₁.rot (φ z) = p.swap := Subtype.ext (by rw [e', e3]; simp [Dart.swap, hp])
        exact Or.inr (Or.inl ⟨hr, hr ▸ hliftEq e''⟩)
      · have hr : S₁.rot (φ z) = q.swap := Subtype.ext (by rw [e', e3]; simp [Dart.swap, hq])
        exact Or.inr (Or.inr ⟨hr, hr ▸ hliftEq e''⟩)
    · show ((φ z).swap).1 = (φ z.swap).1
      have hns : ¬ σ ⊆ {z.1.1, z.1.2} := fun hs => by
        rw [hσ, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with ⟨e1 | e1, e2 | e2⟩
        exacts [hab (e1.trans e2.symm), h1 (Subtype.ext (Prod.ext e1.symm e2.symm)),
          h2 (Subtype.ext (Prod.ext e2.symm e1.symm)), hab (e1.trans e2.symm)]
      rw [hφ z.swap]
      show ((φ z).1.2, (φ z).1.1) = liftPair σ (z.1.2, z.1.1)
      rw [hφ z, liftPair, liftPair, if_neg hns, if_neg fun hs => hns (by rwa [Finset.pair_comm])]
    all_goals simp [DiscClosure.toMap, Dart.flip_apply, Dart.swap, hp, hq, Fin.castSucc_ne_last,
      hab, hac, hbc, hab.symm, hbc', hbc'.symm, hcc.symm]

end ShortProofs.TuraevViroExtended
