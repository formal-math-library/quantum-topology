import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Apply

/-!
# Lines assembled from blocks

A line of ends is assembled from blocks when the blocks are inserted in it one after the other,
each as one segment between the ends that are there. Closing two opposite neighbours of such a
line is a contraction of the blocks. So a picture with named ends contracts to its value.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe w v u x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type x} {F : κ → C}

open SlicedNet (padEnds_congr padEnds_interchange)

/-- The line `ℓ` with the vector `v` is assembled from the blocks `S`. -/
inductive Assembles : ∀ ℓ : List (TangleEnd κ), List (Block F) →
    (𝟙_ C ⟶ endsObject F ℓ) → Prop
  | nil : Assembles [] [] (𝟙 (𝟙_ C))
  | insert (l r : List (TangleEnd κ)) {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F (l ++ r)}
      (h : Assembles (l ++ r) S v) (w : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F w) :
      Assembles (l ++ (w ++ r)) (⟨w, φ⟩ :: S) (v ≫ padEnds F l r (s := []) (t := w) φ)

omit [RightRigidCategory C] in
/-- Transport along an equality of lines. -/
theorem Assembles.of_heq [RightRigidCategory C] {F : κ → C} {ℓ ℓ' : List (TangleEnd κ)}
    {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F ℓ} {v' : 𝟙_ C ⟶ endsObject F ℓ'}
    (h : Assembles ℓ S v) (e : ℓ = ℓ') (hv : HEq v v') : Assembles ℓ' S v' := by
  subst e; rw [← eq_of_heq hv]; exact h

/-- The three positions of a segment in a line that has a segment `w` between `l'` and `r'`, and
the two ways in which it straddles an end of `w`. -/
theorem split_segment {α : Type*} {l' w r' l r : List α} {a b : α} (hw : w ≠ [])
    (h : l' ++ (w ++ r') = l ++ ([a, b] ++ r)) :
    (∃ m, l' = l ++ ([a, b] ++ m) ∧ r = m ++ (w ++ r')) ∨
    (∃ m, r' = m ++ ([a, b] ++ r) ∧ l = l' ++ (w ++ m)) ∨
    (∃ u t, w = u ++ ([a, b] ++ t) ∧ l = l' ++ u ∧ r = t ++ r') ∨
    (∃ t, l' = l ++ [a] ∧ w = b :: t ∧ r = t ++ r') ∨
    (∃ t, r' = b :: r ∧ w = t ++ [a] ∧ l = l' ++ t) := by
  rcases List.append_eq_append_iff.1 h with ⟨u, hu, hu'⟩ | ⟨m, hm, hm'⟩
  · -- the segment begins in `w ++ r'`
    rcases List.append_eq_append_iff.1 hu' with ⟨m, hm, hm'⟩ | ⟨t, ht, ht'⟩
    · exact Or.inr (Or.inl ⟨m, hm', by rw [hu, hm]⟩)
    · rcases t with _ | ⟨c, _ | ⟨d, t⟩⟩
      · exact Or.inr (Or.inl ⟨[], by simpa using ht'.symm, by simp [hu, ht]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, ht'.2.symm, by rw [ht, ht'.1], hu⟩)))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
        obtain ⟨rfl, rfl, rfl⟩ := ht'
        exact Or.inr (Or.inr (Or.inl ⟨u, t, ht, hu, rfl⟩))
  · rcases m with _ | ⟨c, _ | ⟨d, m⟩⟩
    · simp only [List.nil_append, List.append_nil] at hm' hm
      subst hm
      rcases w with _ | ⟨c, _ | ⟨d, t⟩⟩
      · exact absurd rfl hw
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨[], hm'.2.symm, by simp [hm'.1], by simp⟩)))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
        obtain ⟨rfl, rfl, rfl⟩ := hm'
        exact Or.inr (Or.inr (Or.inl ⟨[], t, rfl, by simp, rfl⟩))
    · rcases w with _ | ⟨d, t⟩
      · exact absurd rfl hw
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
        obtain ⟨rfl, rfl, rfl⟩ := hm'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hm, rfl, rfl⟩)))
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
      exact Or.inl ⟨m, hm, rfl⟩

/-- The three positions of one end in a line that has a segment `w` between `l'` and `r'`. -/
theorem split_end {α : Type*} {l' w r' l r : List α} {a : α}
    (h : l' ++ (w ++ r') = l ++ ([a] ++ r)) :
    (∃ m, l' = l ++ ([a] ++ m) ∧ r = m ++ (w ++ r')) ∨
    (∃ m, r' = m ++ ([a] ++ r) ∧ l = l' ++ (w ++ m)) ∨
    (∃ u t, w = u ++ ([a] ++ t) ∧ l = l' ++ u ∧ r = t ++ r') := by
  rcases List.append_eq_append_iff.1 h with ⟨u, hu, hu'⟩ | ⟨m, hm, hm'⟩
  · rcases List.append_eq_append_iff.1 hu' with ⟨m, hm, hm'⟩ | ⟨_ | ⟨c, t⟩, ht, ht'⟩
    · exact Or.inr (Or.inl ⟨m, hm', by rw [hu, hm]⟩)
    · exact Or.inr (Or.inl ⟨[], by simpa using ht'.symm, by simp [hu, ht]⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      exact Or.inr (Or.inr ⟨u, t, ht, hu, rfl⟩)
  · rcases m with _ | ⟨c, m⟩
    · simp only [List.nil_append, List.append_nil] at hm' hm
      subst hm
      rcases w with _ | ⟨c, t⟩
      · exact Or.inr (Or.inl ⟨[], by simpa using hm'.symm, by simp⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'
        exact Or.inr (Or.inr ⟨[], t, rfl, by simp, rfl⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      exact Or.inl ⟨m, hm, rfl⟩

variable [PivotalCategory C]

/-- Whatever follows, the blocks `S` evaluate to what `R` evaluates to. -/
def Reduces (S R : List (Block F)) : Prop :=
  ∀ (T : List (Block F)) (z : End (𝟙_ C)), Evaluates (R ++ T) z → Evaluates (S ++ T) z

/-- Reduction is reflexive. -/
theorem Reduces.refl (S : List (Block F)) : Reduces S S := fun _ _ h => h

/-- Reduction is transitive. -/
theorem Reduces.trans {S R Q : List (Block F)} (h : Reduces S R) (h' : Reduces R Q) :
    Reduces S Q :=
  fun T z hz => h T z (h' T z hz)

/-- Applying to a segment commutes with bringing it to the back. -/
theorem exists_apply_back (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))) (g : endsObject F s ⟶ endsObject F t) :
    ∃ χ : 𝟙_ C ⟶ endsObject F ((r ++ l) ++ (s ++ [])),
      IsRotation (⟨_, φ⟩ : Block F) ⟨_, χ⟩ ∧
        IsRotation (apply l r φ g) (apply (r ++ l) [] χ g) := by
  let θ : 𝟙_ C ⟶ endsObject F (s ++ (r ++ l)) := rotateBlock (endObject F) l (s ++ r) φ ≫
    eqToHom (congrArg (endsObject F) (List.append_assoc s r l))
  refine ⟨rotateBlock (endObject F) s (r ++ l) θ ≫
    eqToHom (congrArg (endsObject F) (by simp : (r ++ l) ++ s = (r ++ l) ++ (s ++ []))), ?_, ?_⟩
  · have h₁ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, θ⟩ := by
      convert IsRotation.rotate (F := F) l (s ++ r) φ using 1
      exact ext' (List.append_assoc ..).symm (comp_eqToHom_heq ..)
    refine h₁.trans ?_
    convert IsRotation.rotate (F := F) s (r ++ l) θ using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  · refine (apply_front l r φ g).trans (IsRotation.trans ?_ (apply_front (r ++ l) [] _ g).symm)
    convert IsRotation.refl (F := F) _ using 1
    refine ext' (by simp [Block.apply]) ?_
    simp only [Block.apply]
    refine endsComp_heq F (s := []) (s' := []) rfl (by simp) (by simp) ?_
      (padEnds_congr rfl (by simp) rfl rfl HEq.rfl)
    refine HEq.trans (comp_eqToHom_heq ..) (HEq.trans ?_ (comp_eqToHom_heq ..).symm)
    refine (rotateBlock_congr F rfl (List.append_nil s) (comp_eqToHom_heq ..)).trans ?_
    rw [rotateBlock_rotateBlock]
    exact comp_eqToHom_heq ..

/-- A block with two opposite neighbours reduces to the block with them closed. -/
theorem reduces_close (u w : List (TangleEnd κ)) (a : TangleEnd κ)
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a, a.flip] ++ w))) :
    Reduces [(⟨_, φ⟩ : Block F)] [apply u w (t := []) φ (capEnd F a)] := by
  obtain ⟨χ, hφ, hχ⟩ := exists_apply_back u w (t := []) φ (capEnd F a)
  exact fun T z hz => .similar (Similar.of_isRotation hφ T)
    (.step (.close (w ++ u) a χ T) (.similar (Similar.of_isRotation hχ.symm T) hz))

/-- Two blocks reduce to the block joined along an edge from the first to the second. -/
theorem reduces_join (u w : List (TangleEnd κ)) (a : TangleEnd κ) (t : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a] ++ w))) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: t)) :
    Reduces [(⟨_, φ⟩ : Block F), ⟨_, ψ⟩] [apply u w φ (bend a t ψ)] := by
  obtain ⟨χ, hφ, hχ⟩ := exists_apply_back u w φ (bend a t ψ)
  exact fun T z hz => .similar (Similar.of_isRotation hφ (⟨_, ψ⟩ :: T))
    (.step (.join (w ++ u) a t χ ψ T) (.similar (Similar.of_isRotation hχ.symm T) hz))

/-- Two blocks reduce to the block joined along an edge that is last in the second. -/
theorem reduces_joinLast (u w : List (TangleEnd κ)) (a : TangleEnd κ) (t : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a.flip] ++ w))) (ψ : 𝟙_ C ⟶ endsObject F (t ++ [a])) :
    Reduces [(⟨_, φ⟩ : Block F), ⟨_, ψ⟩] [apply u w φ (bendLast a t ψ)] := by
  obtain ⟨e, _ | _⟩ := a
  · have hb := eq_of_heq (bendLast_rotateBlock (F := F) (e, true)
      (rotateBlock (endObject F) t [(e, false)] ψ))
    intro T z hz
    refine .similar ((Similar.of_isRotation (IsRotation.rotate t [(e, false)] ψ) T).cons _)
      (reduces_join u w (e, true) t φ _ T z ?_)
    have hr := rotateBlock_rotateBlock (endObject F) t [(e, false)] ψ
    exact (hb.symm.trans (congrArg (bendLast (e, false) t) hr)) ▸ hz
  · have hb := eq_of_heq (bendLast_rotateBlock (F := F) (e, false)
      (rotateBlock (endObject F) t [(e, true)] ψ))
    intro T z hz
    refine .similar ((Similar.of_isRotation (IsRotation.rotate t [(e, true)] ψ) T).cons _)
      (reduces_join u w (e, false) t φ _ T z ?_)
    have hr := rotateBlock_rotateBlock (endObject F) t [(e, true)] ψ
    exact (hb.symm.trans (congrArg (bendLast (e, true) t) hr)) ▸ hz

/-- Reduction of some blocks among others. -/
theorem Reduces.append {S R : List (Block F)} (h : Reduces S R) (Q : List (Block F)) :
    Reduces (S ++ Q) (R ++ Q) := fun T z hz => by
  rw [List.append_assoc] at hz ⊢
  exact h _ z hz

/-- The order of the blocks does not matter. -/
theorem Reduces.of_perm {S R : List (Block F)} (h : S.Perm R) : Reduces S R :=
  fun T _ hz => .similar (Similar.of_perm (h.append_right T)) hz

/-- Reduction keeps a block in front. -/
theorem Reduces.cons {S R : List (Block F)} (h : Reduces S R) (B : Block F) :
    Reduces (B :: S) (B :: R) :=
  ((Reduces.of_perm (List.perm_append_singleton B S).symm).trans (h.append [B])).trans
    (Reduces.of_perm (List.perm_append_singleton B R))

omit [PivotalCategory C] in
/-- A morphism applied to one end of an assembled line is applied to the block of that end. -/
theorem Assembles.exists_apply {ℓ : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ S v) :
    ∀ (l r t : List (TangleEnd κ)) (a : TangleEnd κ) (g : endsObject F [a] ⟶ endsObject F t)
      (e : ℓ = l ++ ([a] ++ r)),
      ∃ (u u' : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a] ++ u')))
        (Q R : List (Block F)), S.Perm (⟨_, φ⟩ :: Q) ∧ R.Perm (apply u u' φ g :: Q) ∧
          Assembles (l ++ (t ++ r)) R
            (v ≫ eqToHom (congrArg (endsObject F) e) ≫ padEnds F l r g) := by
  induction h with
  | nil => intro l r t a g e; simp at e
  | @insert l' r' S v h w φ ih =>
    intro l r t a g e
    rcases split_end e with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨u, u', rfl, rfl, rfl⟩
    · -- to the left of the block
      obtain ⟨x, x', χ, Q, R, hS, hR, hA⟩ := ih l (m ++ ([] ++ r')) t a g (by simp)
      refine ⟨x, x', χ, ⟨w, φ⟩ :: Q, ⟨w, φ⟩ :: R, (hS.cons _).trans (List.Perm.swap ..),
        (hR.cons _).trans (List.Perm.swap ..), ?_⟩
      refine ((hA.of_heq (ℓ' := (l ++ (t ++ m)) ++ r') (by simp) (comp_eqToHom_heq _
        (congrArg (endsObject F)
            (by simp : l ++ (t ++ (m ++ ([] ++ r'))) = (l ++ (t ++ m)) ++ r'))).symm
        ).insert (l ++ (t ++ m)) r' w φ).of_heq (by simp) ?_
      refine ((comp_eqToHom_heq _ (congrArg (endsObject F)
        (by simp : (l ++ (t ++ m)) ++ (w ++ r') = l ++ (t ++ (m ++ (w ++ r')))))).symm).trans
        (heq_of_eq ?_)
      simp only [Category.assoc]
      have hi := padEnds_interchange (s := [a]) (t := t) (s' := []) (t' := w) l m r' g φ
      erw [reassoc_of% hi]
      simp
    · -- to the right of the block
      obtain ⟨x, x', χ, Q, R, hS, hR, hA⟩ := ih (l' ++ m) r t a g (by simp)
      refine ⟨x, x', χ, ⟨w, φ⟩ :: Q, ⟨w, φ⟩ :: R, (hS.cons _).trans (List.Perm.swap ..),
        (hR.cons _).trans (List.Perm.swap ..), ?_⟩
      refine ((hA.of_heq (ℓ' := l' ++ (m ++ (t ++ r))) (by simp) (comp_eqToHom_heq _
        (congrArg (endsObject F) (by simp : l' ++ m ++ (t ++ r) = l' ++ (m ++ (t ++ r))))).symm
        ).insert l' (m ++ (t ++ r)) w φ).of_heq (by simp) ?_
      refine ((comp_eqToHom_heq _ (congrArg (endsObject F)
        (by simp : l' ++ (w ++ (m ++ (t ++ r))) = l' ++ (w ++ m) ++ (t ++ r)))).symm).trans
        (heq_of_eq ?_)
      simp only [Category.assoc]
      have hi := padEnds_interchange (s := []) (t := w) (s' := [a]) (t' := t) l' m r φ g
      erw [hi]
      simp
    · -- in the block
      refine ⟨u, u', φ, S, apply u u' (s := [a]) φ g :: S, List.Perm.refl _, List.Perm.refl _,
        (h.insert l' r' _ (φ ≫ padEnds F u u' (s := [a]) g)).of_heq (by simp) ?_⟩
      refine (heq_of_eq ((congrArg (v ≫ ·) (padEnds_comp F l' r' (s := []) φ
        (padEnds F u u' (s := [a]) g))).trans (Category.assoc ..).symm)).trans ?_
      refine heq_comp rfl rfl (by simp) HEq.rfl ?_
      exact (padEnds_padEnds F u u' l' r' g).trans (eqToHom_comp_heq ..).symm

/-- Bending among identities is the block beside the end followed by the death. -/
theorem padEnds_bend (l r t : List (TangleEnd κ)) (a : TangleEnd κ)
    (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: t)) :
    HEq (padEnds F l r (bend a t ψ))
      (padEnds F (l ++ [a]) r (s := []) (t := a.flip :: t) ψ ≫
        eqToHom (congrArg (endsObject F)
          (by simp : (l ++ [a]) ++ ((a.flip :: t) ++ r) = l ++ ([a, a.flip] ++ (t ++ r)))) ≫
          padEnds F l (t ++ r) (s := [a, a.flip]) (t := []) (capEnd F a)) := by
  rw [bend, padEnds_comp, padEnds_comp, padEnds_eqToHom F l r
    (by simp : [a] ++ (a.flip :: t ++ []) = [] ++ ([a, a.flip] ++ t))]
  refine endsComp_heq F (by simp) (by simp) (by simp) ?_ ?_
  · exact (padEnds_padEnds F [a] [] l r (s := []) ψ).trans
      (padEnds_congr rfl (List.nil_append r) rfl rfl HEq.rfl)
  · refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
    exact (padEnds_padEnds F [] t l r (s := [a, a.flip]) (t := []) (capEnd F a)).trans
      (padEnds_congr (List.append_nil l) rfl rfl rfl HEq.rfl)

/-- Bending from a block with the opposite end last, among identities. -/
theorem padEnds_bendLast (l r t : List (TangleEnd κ)) (a : TangleEnd κ)
    (ψ : 𝟙_ C ⟶ endsObject F (t ++ [a])) :
    HEq (padEnds F l r (bendLast a t ψ))
      (padEnds F l ([a.flip] ++ r) (s := []) (t := t ++ [a]) ψ ≫
        eqToHom (congrArg (endsObject F) (by simp : l ++ ((t ++ [a]) ++ ([a.flip] ++ r)) =
          (l ++ t) ++ ([a, a.flip] ++ r))) ≫
          padEnds F (l ++ t) r (s := [a, a.flip]) (t := []) (capEnd F a)) := by
  have hc : HEq (padEnds F l r (padEnds F t [] (s := [a, a.flip]) (t := [])
      (capEnd F a) ≫ eqToHom (congrArg (endsObject F) (by simp : t ++ ([] ++ []) = t))))
      (padEnds F (l ++ t) r (s := [a, a.flip]) (t := []) (capEnd F a)) := by
    rw [padEnds_comp, padEnds_eqToHom F l r (by simp : t ++ ([] ++ []) = t)]
    refine (comp_eqToHom_heq ..).trans ?_
    exact (padEnds_padEnds F t [] l r (s := [a, a.flip]) (t := []) (capEnd F a)).trans
      (padEnds_congr rfl (List.nil_append r) rfl rfl HEq.rfl)
  rw [bendLast, padEnds_comp, padEnds_comp, padEnds_eqToHom F l r
    (by simp : [] ++ (t ++ [a] ++ [a.flip]) = t ++ ([a, a.flip] ++ []))]
  refine endsComp_heq F (by simp) (by simp) (by simp) ?_ ?_
  · exact (padEnds_padEnds F [] [a.flip] l r (s := []) ψ).trans
      (padEnds_congr (List.append_nil l) rfl rfl rfl HEq.rfl)
  · exact (eqToHom_comp_heq ..).trans (hc.trans (eqToHom_comp_heq ..).symm)

omit [PivotalCategory C] in
/-- A scalar among identities multiplies. -/
theorem comp_padEnds_smul_id {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (l r : List (TangleEnd κ)) (c : k) {X : C}
    (v : X ⟶ endsObject F (l ++ ([] ++ r))) :
    v ≫ padEnds F l r (s := []) (t := []) (c • 𝟙 (𝟙_ C)) = c • v := by
  have : padEnds F l r (s := []) (t := []) (c • 𝟙 (𝟙_ C)) =
      c • 𝟙 (endsObject F (l ++ ([] ++ r))) := by
    simp [padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp]
  rw [this, Linear.comp_smul, Category.comp_id]

/-- Closing two opposite neighbours of an assembled line contracts the blocks. -/
theorem Assembles.exists_cap (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
    {ℓ : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ S v) :
    ∀ (l r : List (TangleEnd κ)) (a : TangleEnd κ) (e : ℓ = l ++ ([a, a.flip] ++ r)),
      ∃ R, Reduces S R ∧ Assembles (l ++ ([] ++ r)) R
        (v ≫ eqToHom (congrArg (endsObject F) e) ≫ padEnds F l r (t := []) (capEnd F a)) := by
  induction h with
  | nil => intro l r a e; simp at e
  | @insert l' r' S v h w φ ih =>
    intro l r a e
    by_cases hw : w = []
    · subst hw
      obtain ⟨c, rfl⟩ := (IsAdditiveSpherical.unit_bijective (k := k) (C := C)).2 φ
      obtain ⟨R, hR, hA⟩ := ih l r a e
      refine ⟨⟨[], c • 𝟙 _⟩ :: R, hR.cons _, (hA.insert l r [] (c • 𝟙 _)).of_heq rfl
        (heq_of_eq ?_)⟩
      refine (comp_padEnds_smul_id l r c _).trans ?_
      refine Eq.trans ?_ (congrArg (fun x => x ≫ _) (comp_padEnds_smul_id l' r' c v).symm)
      exact (Linear.smul_comp ..).symm
    rcases split_segment hw e with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨u, t, rfl, rfl, rfl⟩ |
      ⟨t, rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl⟩
    · obtain ⟨R, hR, hA⟩ := ih l (m ++ ([] ++ r')) a (by simp)
      refine ⟨⟨w, φ⟩ :: R, hR.cons _, ?_⟩
      refine ((hA.of_heq (ℓ' := (l ++ ([] ++ m)) ++ r') (by simp) (comp_eqToHom_heq _
        (congrArg (endsObject F)
          (by simp : l ++ ([] ++ (m ++ ([] ++ r'))) = (l ++ ([] ++ m)) ++ r'))).symm
        ).insert (l ++ ([] ++ m)) r' w φ).of_heq (by simp) ?_
      refine ((comp_eqToHom_heq _ (congrArg (endsObject F)
        (by simp : (l ++ ([] ++ m)) ++ (w ++ r') = l ++ ([] ++ (m ++ (w ++ r')))))).symm).trans
        (heq_of_eq ?_)
      simp only [Category.assoc]
      have hi := padEnds_interchange (s := [a, a.flip]) (t := []) (s' := []) (t' := w) l m r'
        (capEnd F a) φ
      erw [reassoc_of% hi]
      simp
    · obtain ⟨R, hR, hA⟩ := ih (l' ++ m) r a (by simp)
      refine ⟨⟨w, φ⟩ :: R, hR.cons _, ?_⟩
      refine ((hA.of_heq (ℓ' := l' ++ (m ++ ([] ++ r))) (by simp) (comp_eqToHom_heq _
        (congrArg (endsObject F)
          (by simp : l' ++ m ++ ([] ++ r) = l' ++ (m ++ ([] ++ r))))).symm
        ).insert l' (m ++ ([] ++ r)) w φ).of_heq (by simp) ?_
      refine ((comp_eqToHom_heq _ (congrArg (endsObject F)
        (by simp : l' ++ (w ++ (m ++ ([] ++ r))) = l' ++ (w ++ m) ++ ([] ++ r)))).symm).trans
        (heq_of_eq ?_)
      simp only [Category.assoc]
      have hi := padEnds_interchange (s := []) (t := w) (s' := [a, a.flip]) (t' := []) l' m r φ
        (capEnd F a)
      erw [hi]
      simp
    · refine ⟨apply u t (t := []) φ (capEnd F a) :: S, (reduces_close u t a φ).append S,
        (h.insert l' r' _ (φ ≫ padEnds F u t (t := []) (capEnd F a))).of_heq (by simp) ?_⟩
      refine (heq_of_eq ((congrArg (v ≫ ·) (padEnds_comp F l' r' (s := []) φ
        (padEnds F u t (t := []) (capEnd F a)))).trans (Category.assoc ..).symm)).trans ?_
      refine heq_comp rfl rfl (by simp) HEq.rfl ?_
      exact (padEnds_padEnds F u t l' r' (t := []) (capEnd F a)).trans (eqToHom_comp_heq ..).symm
    · obtain ⟨x, x', χ, Q, R, hS, hR, hA⟩ := h.exists_apply l r' t a (bend a t φ) (by simp)
      refine ⟨R, ((Reduces.of_perm ((hS.cons _).trans (List.Perm.swap ..))).trans
        ((reduces_join x x' a t χ φ).append Q)).trans (Reduces.of_perm hR.symm), ?_⟩
      refine hA.of_heq (by simp) ?_
      refine HEq.trans ?_ (heq_of_eq (Category.assoc ..).symm)
      refine heq_comp rfl rfl (by simp) HEq.rfl ?_
      exact (eqToHom_comp_heq ..).trans (padEnds_bend l r' t a φ)
    · obtain ⟨x, x', χ, Q, R, hS, hR, hA⟩ :=
        h.exists_apply l' r t a.flip (bendLast a t φ) (by simp)
      refine ⟨R, ((Reduces.of_perm ((hS.cons _).trans (List.Perm.swap ..))).trans
        ((reduces_joinLast x x' a t χ φ).append Q)).trans (Reduces.of_perm hR.symm), ?_⟩
      refine hA.of_heq (by simp) ?_
      refine HEq.trans ?_ (heq_of_eq (Category.assoc ..).symm)
      refine heq_comp rfl rfl (by simp) HEq.rfl ?_
      exact (eqToHom_comp_heq ..).trans (padEnds_bendLast l' r t a φ)

/-- The line `ℓ` with the vector `v` is drawn from the blocks `S` by inserting blocks and closing
opposite neighbours. -/
inductive Drawn : ∀ ℓ : List (TangleEnd κ), List (Block F) →
    (𝟙_ C ⟶ endsObject F ℓ) → Prop
  | nil : Drawn [] [] (𝟙 (𝟙_ C))
  | insert (l r : List (TangleEnd κ)) {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F (l ++ r)}
      (h : Drawn (l ++ r) S v) (w : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F w) :
      Drawn (l ++ (w ++ r)) (⟨w, φ⟩ :: S) (v ≫ padEnds F l r (s := []) (t := w) φ)
  | cap (l r : List (TangleEnd κ)) (a : TangleEnd κ) {S : List (Block F)}
      {v : 𝟙_ C ⟶ endsObject F (l ++ ([a, a.flip] ++ r))}
      (h : Drawn (l ++ ([a, a.flip] ++ r)) S v) :
      Drawn (l ++ ([] ++ r)) S (v ≫ padEnds F l r (t := []) (capEnd F a))

/-- Transport of a drawing along an equality of lines. -/
theorem Drawn.of_heq {ℓ ℓ' : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} {v' : 𝟙_ C ⟶ endsObject F ℓ'} (h : Drawn ℓ S v) (e : ℓ = ℓ')
    (hv : HEq v v') : Drawn ℓ' S v' := by
  subst e; rw [← eq_of_heq hv]; exact h

/-- The blocks of a drawing reduce to blocks from which its line is assembled. -/
theorem Drawn.exists_assembles (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
    {ℓ : List (TangleEnd κ)} {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F ℓ}
    (h : Drawn ℓ S v) : ∃ R, Reduces S R ∧ Assembles ℓ R v := by
  induction h with
  | nil => exact ⟨[], .refl _, .nil⟩
  | insert l r _ w φ ih =>
    obtain ⟨R, hR, hA⟩ := ih
    exact ⟨⟨w, φ⟩ :: R, hR.cons _, hA.insert l r w φ⟩
  | cap l r a _ ih =>
    obtain ⟨R, hR, hA⟩ := ih
    obtain ⟨Q, hQ, hA'⟩ := hA.exists_cap k l r a rfl
    exact ⟨Q, hR.trans hQ, by simpa using hA'⟩

omit [PivotalCategory C] in
/-- An empty assembled line consists of empty blocks, its vector their product. -/
theorem Assembles.exists_scalars {ℓ : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ S v) (e : ℓ = []) :
    ∃ zs : List (End (𝟙_ C)), S = zs.map (fun z => (⟨[], z⟩ : Block F)) ∧ HEq v zs.prod := by
  induction h with
  | nil => exact ⟨[], rfl, HEq.rfl⟩
  | @insert l r S v _ w φ ih =>
    obtain ⟨rfl, rfl, rfl⟩ : l = [] ∧ w = [] ∧ r = [] := by simpa using e
    obtain ⟨zs, rfl, hv⟩ := ih rfl
    obtain rfl := eq_of_heq hv
    refine ⟨φ :: zs, rfl, heq_of_eq ?_⟩
    have hp : (List.prod (α := End (𝟙_ C)) (φ :: zs) : 𝟙_ C ⟶ 𝟙_ C) =
        (zs.prod : End (𝟙_ C)) ≫ φ := List.prod_cons
    refine Eq.trans ?_ hp.symm
    show (zs.prod : End (𝟙_ C)) ≫ padEnds F [] [] (s := []) (t := []) φ =
      (zs.prod : End (𝟙_ C)) ≫ φ
    congr 1
    change padEnds F [] [] (s := []) (t := []) φ = φ
    simp only [padEnds, tensorListAppendIso_nil, Iso.symm_hom, Iso.symm_inv]
    dsimp [endsObject]
    monoidal

/-- The blocks of a drawing with an empty line evaluate to its vector. -/
theorem Drawn.evaluates (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
    {S : List (Block F)} {v : 𝟙_ C ⟶ endsObject F ([] : List (TangleEnd κ))}
    (h : Drawn [] S v) : Evaluates S (v : End (𝟙_ C)) := by
  obtain ⟨R, hR, hA⟩ := h.exists_assembles k
  obtain ⟨zs, rfl, hv⟩ := hA.exists_scalars rfl
  obtain rfl := eq_of_heq hv
  simpa using hR [] zs.prod (by simpa using Evaluates.scalar zs)

end Canon.StringNet.Block
