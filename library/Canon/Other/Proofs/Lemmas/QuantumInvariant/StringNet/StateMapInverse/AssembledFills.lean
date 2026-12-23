import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Move
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.Fills

/-!
# Assembled lines are filled by their blocks

A line assembled from blocks by inserting them between the ends that are there stays assembled
when it is rotated, so every contraction at the line is a contraction of the blocks: the blocks
may stand in the place of the line, and side by side they fill their juxtaposition.

## Main results

* `Canon.StringNet.Block.Assembles.rotate`: a rotated assembled line is assembled.
* `Canon.StringNet.Block.Assembles.fills`: the blocks of an assembled line fill it.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe w' v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {F : κ → C}

open SlicedNet (padEnds_congr padEnds_interchange)

/-- An assembled line inserted in an assembled line gives an assembled line. -/
theorem Assembles.insert_assembles {ℓ : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ S v) :
    ∀ (l r : List (TangleEnd κ)) {R : List (Block F)} {v' : 𝟙_ C ⟶ endsObject F (l ++ r)},
      Assembles (l ++ r) R v' →
        Assembles (l ++ (ℓ ++ r)) (S ++ R) (v' ≫ padEnds F l r (s := []) (t := ℓ) v) := by
  induction h with
  | nil =>
    intro l r R v' h'
    refine h'.of_heq rfl (heq_of_eq ?_)
    have h1 := padEnds_eqToHom (F := F) l r (s := []) (t := []) rfl
    exact ((congrArg (v' ≫ ·) h1).trans (Category.comp_id v')).symm
  | @insert l₀ r₀ S v _ w φ ih =>
    intro l r R v' h'
    refine (((ih l r h').of_heq (ℓ' := (l ++ l₀) ++ (r₀ ++ r)) (by simp) (comp_eqToHom_heq _
      (congrArg (endsObject F) (by simp : l ++ ((l₀ ++ r₀) ++ r) =
        (l ++ l₀) ++ (r₀ ++ r)))).symm).insert (l ++ l₀) (r₀ ++ r) w φ).of_heq (by simp) ?_
    refine HEq.trans ?_ (heq_of_eq (congrArg (v' ≫ ·)
      (padEnds_comp F l r (s := []) v (padEnds F l₀ r₀ (s := []) (t := w) φ)))).symm
    refine HEq.trans (heq_of_eq (Category.assoc ..)) (HEq.trans (heq_of_eq (Category.assoc ..))
      (heq_comp rfl rfl (by simp) HEq.rfl (heq_comp rfl rfl (by simp) HEq.rfl ?_)))
    exact (eqToHom_comp_heq ..).trans (padEnds_padEnds F l₀ r₀ l r (s := []) (t := w) φ).symm

variable [PivotalCategory C]

/-- A rotated assembled line is assembled from rotated blocks. -/
theorem Assembles.rotate {ℓ : List (TangleEnd κ)} {S : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ S v) :
    ∀ (p q : List (TangleEnd κ)) (e : ℓ = p ++ q),
      ∃ S', Similar S S' ∧ Assembles (q ++ p) S'
        (rotateBlock (endObject F) p q (v ≫ eqToHom (congrArg (endsObject F) e))) := by
  induction h with
  | nil =>
    intro p q e
    obtain ⟨rfl, rfl⟩ : p = [] ∧ q = [] := by simpa using e.symm
    refine ⟨[], .refl _, Assembles.nil.of_heq rfl (HEq.symm ?_)⟩
    rw [rotateBlock_nil_left]
    exact (comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)
  | @insert l r S v h₀ w φ ih =>
    intro p q e
    rcases List.append_eq_append_iff.1 e with ⟨u, rfl, hwr⟩ | ⟨m, rfl, rfl⟩
    · rcases List.append_eq_append_iff.1 hwr with ⟨m, rfl, rfl⟩ | ⟨w₂, rfl, rfl⟩
      · -- the cut is to the right of the block
        obtain ⟨S', hS, hA⟩ := ih (l ++ m) q (by simp)
        refine ⟨⟨w, φ⟩ :: S', hS.cons _, ((hA.of_heq (ℓ' := (q ++ l) ++ m) (by simp)
          (comp_eqToHom_heq _ (congrArg (endsObject F) (List.append_assoc q l m).symm)).symm
            ).insert (q ++ l) m w φ).of_heq (by simp) ?_⟩
        let f : 𝟙_ C ⟶ endsObject F ((l ++ m) ++ q) :=
          v ≫ eqToHom (congrArg (endsObject F) (by simp : l ++ (m ++ q) = (l ++ m) ++ q))
        let g : endsObject F (l ++ m) ⟶ endsObject F (l ++ (w ++ m)) :=
          eqToHom (congrArg (endsObject F) (by simp : l ++ m = l ++ ([] ++ m))) ≫
            padEnds F l m (s := []) (t := w) φ
        have hf : HEq ((v ≫ padEnds F l (m ++ q) (s := []) (t := w) φ) ≫
            eqToHom (congrArg (endsObject F) e)) (f ≫ padRight F g q) := by
          refine (comp_eqToHom_heq ..).trans (heq_comp rfl (by simp) (by simp)
            (comp_eqToHom_heq ..).symm ?_)
          refine ((heq_of_eq (padEnds_nil_left F q g).symm).trans ?_).symm
          refine (padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).trans ?_
          exact (padEnds_padEnds F l m [] q (s := []) (t := w) φ).trans
            (padEnds_congr rfl rfl rfl rfl HEq.rfl)
        rw [eq_of_heq hf, rotateBlock_comp_padRight]
        refine heq_comp rfl (by simp) (by simp) (comp_eqToHom_heq ..) ?_
        refine HEq.trans ?_ (padEnds_nil_right F q g)
        refine HEq.trans ?_ (padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).symm
        exact ((padEnds_padEnds F l m q [] (s := []) (t := w) φ).trans
          (padEnds_congr rfl (List.append_nil m) rfl rfl HEq.rfl)).symm
      · -- the cut is in the block
        obtain ⟨S', hS, hA⟩ := ih l r rfl
        let φ' : 𝟙_ C ⟶ endsObject F (w₂ ++ u) := rotateBlock (endObject F) u w₂ φ
        let v' : 𝟙_ C ⟶ endsObject F (r ++ l) :=
          rotateBlock (endObject F) l r (v ≫ eqToHom (congrArg (endsObject F) rfl))
        have hB : Assembles (w₂ ++ u) [(⟨w₂ ++ u, φ'⟩ : Block F)] φ' := by
          refine (Assembles.nil.insert [] [] (w₂ ++ u) φ').of_heq (by simp) ?_
          exact (heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (s := []) φ')
        refine ⟨S' ++ [⟨w₂ ++ u, φ'⟩], (Similar.of_isRotation (.rotate u w₂ φ) S).trans
          (((hS.cons _)).trans (.of_perm (List.perm_append_singleton _ S').symm)),
          (hA.insert_assembles w₂ u hB).of_heq (by simp) ?_⟩
        rw [rotateBlock_append]
        refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
        -- rotate the part before the block, then exchange it with the block
        have hrot : HEq (rotateBlock (endObject F) l (u ++ (w₂ ++ r))
            ((((v ≫ padEnds F l r (s := []) (t := u ++ w₂) φ) ≫
              eqToHom (congrArg (endsObject F) e)) ≫
              eqToHom (congrArg (endsObject F) (List.append_assoc l u (w₂ ++ r))))))
            (v' ≫ padEnds F [] (r ++ l) (s := []) (t := u ++ w₂) φ) := by
          have h1 : HEq (((v ≫ padEnds F l r (s := []) (t := u ++ w₂) φ) ≫
              eqToHom (congrArg (endsObject F) e)) ≫
              eqToHom (congrArg (endsObject F) (List.append_assoc l u (w₂ ++ r))))
              ((v ≫ eqToHom (congrArg (endsObject F) rfl)) ≫
                padLeft F l (padRight F (s := []) (t := u ++ w₂) φ r)) := by
            refine (comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans ?_)
            exact heq_of_eq (by simp only [eqToHom_refl, Category.comp_id]; rfl)
          refine (rotateBlock_congr F rfl (by simp) h1).trans ?_
          refine (heq_of_eq (rotateBlock_comp_padLeft F l (m := r)
            (v ≫ eqToHom (congrArg (endsObject F) rfl))
            (padRight F (s := []) (t := u ++ w₂) φ r))).trans ?_
          refine heq_comp rfl rfl (by simp) HEq.rfl ?_
          refine (endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (padRight_append F (s := []) φ r l)).trans ?_
          exact heq_of_eq (padEnds_nil_left F (s := []) (r ++ l) φ).symm
        let φ'' : 𝟙_ C ⟶ endsObject F (u ++ (w₂ ++ ([] ++ []))) :=
          φ ≫ eqToHom (congrArg (endsObject F) (by simp : u ++ w₂ = u ++ (w₂ ++ ([] ++ []))))
        have hφ : HEq φ'' φ := comp_eqToHom_heq ..
        have hswap : HEq (v' ≫ padEnds F [] (r ++ l) (s := []) (t := u ++ w₂) φ)
            (φ'' ≫ padLeft F u (padEnds F w₂ [] (s := []) (t := r ++ l) v')) := by
          have hi := padEnds_interchange (F := F) (s := []) (t := u ++ w₂) (s' := [])
            (t' := r ++ l) [] [] [] φ v'
          refine HEq.symm (HEq.trans ?_ (((heq_of_eq hi).trans (eqToHom_comp_heq ..)).trans ?_))
          · refine heq_comp rfl (by simp) (by simp)
              (hφ.trans (padEnds_nil_nil (s := []) φ).symm) ?_
            refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
            refine (padEnds_nil_right F u _).symm.trans ((padEnds_padEnds F w₂ [] u []
              (s := []) (t := r ++ l) v').trans (padEnds_congr (by simp) rfl rfl rfl HEq.rfl))
          · refine heq_comp rfl (by simp) (by simp) (padEnds_nil_nil (s := []) v') ?_
            refine (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_)
            exact padEnds_congr rfl (by simp) rfl rfl HEq.rfl
        refine HEq.trans ?_ (rotateBlock_congr F rfl (by simp)
          ((comp_eqToHom_heq ..).trans (hrot.trans hswap))).symm
        rw [rotateBlock_comp_padLeft]
        refine heq_comp rfl (by simp) (by simp) (rotateBlock_congr F rfl (by simp) hφ).symm ?_
        refine HEq.trans ?_ (heq_of_eq (padEnds_nil_left F u _))
        exact ((padEnds_padEnds F w₂ [] [] u (s := []) (t := r ++ l) v').trans
          (padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm
    · -- the cut is to the left of the block
      obtain ⟨S', hS, hA⟩ := ih p (m ++ r) (by simp)
      refine ⟨⟨w, φ⟩ :: S', hS.cons _, ((hA.of_heq (ℓ' := m ++ (r ++ p)) (by simp)
        (comp_eqToHom_heq _ (congrArg (endsObject F) (List.append_assoc m r p))).symm
          ).insert m (r ++ p) w φ).of_heq (by simp) ?_⟩
      let f : 𝟙_ C ⟶ endsObject F (p ++ (m ++ r)) :=
        v ≫ eqToHom (congrArg (endsObject F) (by simp : (p ++ m) ++ r = p ++ (m ++ r)))
      let g : endsObject F (m ++ r) ⟶ endsObject F (m ++ (w ++ r)) :=
        eqToHom (congrArg (endsObject F) (by simp : m ++ r = m ++ ([] ++ r))) ≫
          padEnds F m r (s := []) (t := w) φ
      have hf : HEq ((v ≫ padEnds F (p ++ m) r (s := []) (t := w) φ) ≫
          eqToHom (congrArg (endsObject F) e)) (f ≫ padLeft F p g) := by
        refine (comp_eqToHom_heq ..).trans (heq_comp rfl (by simp) (by simp)
          (comp_eqToHom_heq ..).symm ?_)
        refine ((padEnds_nil_right F p g).symm.trans ?_).symm
        refine (padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).trans ?_
        exact (padEnds_padEnds F m r p [] (s := []) (t := w) φ).trans
          (padEnds_congr rfl (List.append_nil r) rfl rfl HEq.rfl)
      rw [eq_of_heq hf, rotateBlock_comp_padLeft]
      refine heq_comp rfl (by simp) (by simp) (comp_eqToHom_heq ..) ?_
      refine HEq.trans ?_ (heq_of_eq (padEnds_nil_left F p g))
      refine HEq.trans ?_ (padEnds_congr rfl rfl (by simp) rfl (eqToHom_comp_heq ..)).symm
      exact ((padEnds_padEnds F m r [] p (s := []) (t := w) φ).trans
        (padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm

/-- An assembled line may be rotated to every block that is a rotation of it. -/
theorem Assembles.exists_of_isRotation {ℓ : List (TangleEnd κ)} {R : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F ℓ} (h : Assembles ℓ R v) {B : Block F}
    (hB : IsRotation (⟨ℓ, v⟩ : Block F) B) :
    ∃ R', Similar R R' ∧ Assembles B.word R' B.vector := by
  generalize hJ : (⟨ℓ, v⟩ : Block F) = J at hB
  obtain ⟨p, q, φ⟩ := hB
  obtain ⟨R', hR, hA⟩ := h.rotate p q (congrArg Block.word hJ)
  refine ⟨R', hR, hA.of_heq rfl (rotateBlock_congr F rfl rfl ?_)⟩
  injection hJ with _ hv
  exact (comp_eqToHom_heq ..).trans hv

/-- A block of one of two similar collections has its partner in the other. -/
theorem Similar.exists_cons {B : Block F} {S T : List (Block F)} (h : Similar (B :: S) T) :
    ∃ B' T', T.Perm (B' :: T') ∧ IsRotation B B' ∧ Similar S T' := by
  obtain ⟨U, hU, hp⟩ := h
  cases hU with
  | cons hB hS => exact ⟨_, _, hp.symm, hB, ⟨_, hS, .refl _⟩⟩

private theorem perm_cases {α : Type*} {J B : α} {A T : List α} (h : (J :: A).Perm (B :: T)) :
    (B = J ∧ A.Perm T) ∨ ∃ A₀, A.Perm (B :: A₀) ∧ T.Perm (J :: A₀) := by
  rcases List.mem_cons.1 (h.symm.subset List.mem_cons_self) with rfl | hB
  · exact Or.inl ⟨rfl, (List.perm_cons _).1 h⟩
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hB
    refine Or.inr ⟨A₁ ++ A₂, List.perm_middle, ?_⟩
    exact (List.perm_cons B).1
      ((h.symm.trans (List.perm_middle.cons J)).trans (List.Perm.swap ..))

/-- The blocks of an assembled line may stand in its place: they fill it. -/
theorem Assembles.fills (k : Type w') [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
    {ℓ : List (TangleEnd κ)} {R : List (Block F)} {v : 𝟙_ C ⟶ endsObject F ℓ}
    (h : Assembles ℓ R v) : Fills R ⟨ℓ, v⟩ := by
  suffices key : ∀ {S : List (Block F)} {z : End (𝟙_ C)}, Evaluates S z →
      ∀ {ℓ : List (TangleEnd κ)} {R A : List (Block F)} {v : 𝟙_ C ⟶ endsObject F ℓ},
        Assembles ℓ R v → Similar S (⟨ℓ, v⟩ :: A) → Evaluates (R ++ A) z by
    intro A z hz
    exact .similar (.of_perm List.perm_append_comm)
      (key hz h (.of_perm (List.perm_append_singleton _ A)))
  intro S z hS
  induction hS with
  | scalar zs =>
    intro ℓ R A v h hs
    obtain ⟨B, T, hp, hB, hA⟩ := hs.symm.exists_cons
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 (hp.symm.subset List.mem_cons_self)
    obtain ⟨zl, zr, rfl⟩ := List.append_of_mem hz₀
    obtain rfl : ℓ = [] := List.eq_nil_of_length_eq_zero hB.isRotated.perm.length_eq
    have hv := hB.eq_of_head_eq List.nodup_nil rfl
    injection hv with _ hv
    subst hv
    obtain ⟨zs', rfl, hv'⟩ := h.exists_scalars rfl
    have hT : T.Perm ((zl ++ zr).map fun z => (⟨[], z⟩ : Block F)) :=
      (List.perm_cons _).1 (hp.symm.trans (by
        erw [List.map_append, List.map_cons, List.map_append]
        exact List.perm_middle))
    let pl : List (End (𝟙_ C)) := zl
    let pr : List (End (𝟙_ C)) := zr
    have key := Evaluates.scalar (F := F) (pl ++ (zs' ++ pr))
    rw [List.prod_append, List.prod_append, ← eq_of_heq hv'] at key
    erw [List.prod_append, List.prod_cons]
    refine .similar ((Similar.append (.refl _) (hA.trans (.of_perm hT))).trans (.of_perm ?_)) key
    erw [List.map_append, List.map_append, List.map_append]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | @similar S T z hs _ ih => exact fun h hs' => ih h (hs.symm.trans hs')
  | @step S T z hst _ ih =>
    intro ℓ R A v h hs
    cases hst with
    | close u a φ S =>
      obtain ⟨B, T, hp, hB, hS⟩ := hs.exists_cons
      rcases perm_cases hp with ⟨rfl, hA⟩ | ⟨A₀, hA, hT⟩
      · -- the pair is in the line
        obtain ⟨R₁, hR₁, h₁⟩ := h.exists_of_isRotation hB.symm
        obtain ⟨R₂, hred, h₂⟩ := h₁.exists_cap k u [] a rfl
        have he : Similar (apply u [] (t := []) φ (capEnd F a) :: S) (⟨_, φ ≫ eqToHom rfl ≫
            padEnds F u [] (s := [a, a.flip]) (t := []) (capEnd F a)⟩ :: A) := by
          simp only [eqToHom_refl, Category.id_comp]
          exact .cons _ (hS.trans (.of_perm hA.symm))
        exact .similar (Similar.append hR₁ (.refl A)) (hred A _ (ih h₂ he))
      · -- the pair is in another block
        have he : Similar (apply u [] (t := []) φ (capEnd F a) :: S)
            (⟨ℓ, v⟩ :: apply u [] (t := []) φ (capEnd F a) :: A₀) :=
          ((hS.trans (.of_perm hT)).cons _).trans (.of_perm (List.Perm.swap ..))
        refine .similar ((Similar.append (.refl R) (.of_perm hA)).trans ?_)
          (.step (.close u a φ (R ++ A₀)) (.similar (.of_perm List.perm_middle.symm) (ih h he)))
        exact (Similar.of_perm List.perm_middle).trans (.of_isRotation hB.symm _)
    | join u a w φ ψ S =>
      obtain ⟨B₁, T₁, hp₁, hB₁, hS₁⟩ := hs.exists_cons
      obtain ⟨B₂, T₂, hp₂, hB₂, hS⟩ := hS₁.exists_cons
      rcases perm_cases hp₁ with ⟨rfl, hA⟩ | ⟨A₁, hA₁, hT₁⟩
      · -- the line is bent through another block
        obtain ⟨R₁, hR₁, h₁⟩ := h.exists_of_isRotation hB₁.symm
        obtain ⟨x, x', χ, Q, R₂, hQ, hR₂, h₂⟩ :=
          h₁.exists_apply u [] w a (bend a w ψ) rfl
        have he : Similar (apply u [] φ (bend a w ψ) :: S) (⟨_, φ ≫ eqToHom rfl ≫
            padEnds F u [] (bend a w ψ)⟩ :: T₂) := by
          simp only [eqToHom_refl, Category.id_comp]
          exact .cons _ hS
        refine .similar (Similar.trans (Similar.append (hR₁.trans (.of_perm hQ))
          ((Similar.of_perm (hA.trans hp₂)).trans (.of_isRotation hB₂.symm T₂))) (.of_perm ?_))
          (reduces_join x x' a w χ ψ (Q ++ T₂) _ (.similar (.of_perm ?_) (ih h₂ he)))
        · exact List.perm_middle.cons _ |>.trans (by simp)
        · exact (hR₂.append_right T₂).symm
      rcases perm_cases (hT₁.symm.trans hp₂) with ⟨rfl, hA₂⟩ | ⟨A₂, hA₂, hT₂⟩
      · -- another block is bent through the line
        obtain ⟨R₁, hR₁, h₁⟩ := h.exists_of_isRotation hB₂.symm
        let χ : 𝟙_ C ⟶ endsObject F (a :: u) :=
          rotateBlock (endObject F) u ([a] ++ []) φ ≫
            eqToHom (congrArg (endsObject F) (by simp : [a] ++ [] ++ u = a :: u))
        let χ' : 𝟙_ C ⟶ endsObject F (a.flip.flip :: u) :=
          χ ≫ eqToHom (congrArg (endsObject F) (by simp : a :: u = a.flip.flip :: u))
        have hχ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, χ'⟩ := by
          convert IsRotation.rotate (F := F) u ([a] ++ []) φ using 1
          exact ext' (by simp) ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
        obtain ⟨x, x', θ, Q, R₂, hQ, hR₂, h₂⟩ :=
          h₁.exists_apply [] w u a.flip (bend a.flip u χ') rfl
        have he : Similar (apply u [] φ (bend a w ψ) :: S) (⟨_, ψ ≫ eqToHom rfl ≫
            padEnds F [] w (s := [a.flip]) (bend a.flip u χ')⟩ :: T₂) := by
          simp only [eqToHom_refl, Category.id_comp]
          refine (Similar.of_isRotation ?_ S).trans (.cons _ hS)
          exact (apply_front u [] φ (bend a w ψ)).trans (isRotation_apply_bend_flip a χ ψ).symm
        refine .similar (Similar.trans (Similar.append (hR₁.trans (.of_perm hQ))
          ((Similar.of_perm (hA₁.trans (hA₂.cons B₁))).trans
            (.of_isRotation (hB₁.symm.trans hχ) T₂))) (.of_perm ?_))
          (reduces_join x x' a.flip u θ χ' (Q ++ T₂) _ (.similar (.of_perm ?_) (ih h₂ he)))
        · exact List.perm_middle.cons _ |>.trans (by simp)
        · exact (hR₂.append_right T₂).symm
      · -- two other blocks are joined
        have he : Similar (apply u [] φ (bend a w ψ) :: S)
            (⟨ℓ, v⟩ :: apply u [] φ (bend a w ψ) :: A₂) :=
          ((hS.trans (.of_perm hT₂)).cons _).trans (.of_perm (List.Perm.swap ..))
        refine .similar ((Similar.append (.refl R) (.of_perm (hA₁.trans (hA₂.cons B₁)))).trans ?_)
          (.step (.join u a w φ ψ (R ++ A₂))
            (.similar (.of_perm List.perm_middle.symm) (ih h he)))
        exact ((Similar.of_perm (List.perm_middle.trans (List.perm_middle.cons B₁))).trans
          (.of_isRotation hB₁.symm _)).trans (.cons _ (.of_isRotation hB₂.symm _))

end Canon.StringNet.Block
