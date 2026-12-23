import Canon.Topology.Knot.Khovanov.Cube.Widening.Agreement


noncomputable section

open CategoryTheory

universe u v w

namespace CategoryTheory

namespace CommCube

namespace OfEdges

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]
  (obj : Finset I → B) (map : ∀ (L : Finset I) (a : I), a ∉ L → (obj L ⟶ obj (insert a L)))

def path : (n : ℕ) → (L L' : Finset I) → (L' \ L).card = n → L ⊆ L' → (obj L ⟶ obj L')
  | 0, L, L', hn, h => eqToHom (congrArg obj (Finset.Subset.antisymm h
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))))
  | n + 1, L, L', hn, h =>
    have hne : (L' \ L).Nonempty := Finset.card_pos.1 (by omega)
    map L hne.choose (Finset.mem_sdiff.1 hne.choose_spec).2 ≫
      path n (insert hne.choose L) L' (by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hne.choose_spec, hn]; rfl)
        (Finset.insert_subset (Finset.mem_sdiff.1 hne.choose_spec).1 h)

def comp (L L' : Finset I) (h : L ⊆ L') : obj L ⟶ obj L' := path obj map _ L L' rfl h

theorem path_eq_comp (n : ℕ) (L L' : Finset I) (hn : (L' \ L).card = n) (h : L ⊆ L') :
    path obj map n L L' hn h = comp obj map L L' h := by
  subst hn; rfl

theorem path_congr (n : ℕ) (L₁ L₂ L' : Finset I) (e : L₁ = L₂) (hn₁ : (L' \ L₁).card = n)
    (hn₂ : (L' \ L₂).card = n) (h₁ : L₁ ⊆ L') (h₂ : L₂ ⊆ L') :
    path obj map n L₁ L' hn₁ h₁ = eqToHom (congrArg obj e) ≫ path obj map n L₂ L' hn₂ h₂ := by
  subst e; rw [eqToHom_refl, Category.id_comp]

theorem path_succ_choose (n : ℕ) (L L' : Finset I) (hn : (L' \ L).card = n + 1) (h : L ⊆ L') :
    ∃ (c : I) (hc : c ∉ L) (hcL : c ∈ L') (hnc : (L' \ insert c L).card = n),
      path obj map (n + 1) L L' hn h =
        map L c hc ≫ path obj map n (insert c L) L' hnc (Finset.insert_subset hcL h) := by
  have hne : (L' \ L).Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨hne.choose, (Finset.mem_sdiff.1 hne.choose_spec).2, (Finset.mem_sdiff.1 hne.choose_spec).1,
    by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hne.choose_spec, hn]; rfl, rfl⟩

variable {obj map}

theorem step_indep (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))) (n : ℕ) :
    ∀ (L L' : Finset I) (a c : I) (ha : a ∉ L) (hc : c ∉ L) (haL : a ∈ L') (hcL : c ∈ L')
      (hna : (L' \ insert a L).card = n) (hnc : (L' \ insert c L).card = n) (hLL : L ⊆ L'),
      map L a ha ≫ path obj map n (insert a L) L' hna (Finset.insert_subset haL hLL) =
        map L c hc ≫ path obj map n (insert c L) L' hnc (Finset.insert_subset hcL hLL) := by
  induction n with
  | zero =>
    intro L L' a c ha hc haL hcL hna hnc hLL
    by_cases hac : a = c
    · subst hac; rfl
    have hac' : a ∉ insert c L := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hac, ha⟩
    exact absurd hnc (Nat.pos_iff_ne_zero.1
      (Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨haL, hac'⟩⟩))
  | succ m ih =>
    intro L L' a c ha hc haL hcL hna hnc hLL
    by_cases hac : a = c
    · subst hac; rfl
    have hca : c ∉ insert a L := by
      simp only [Finset.mem_insert, not_or]; exact ⟨fun e => hac e.symm, hc⟩
    have hac' : a ∉ insert c L := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hac, ha⟩
    have card1 : (L' \ insert c (insert a L)).card = m := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hcL, hca⟩), hna]
      rfl
    have card2 : (L' \ insert a (insert c L)).card = m := by
      rw [Finset.insert_comm]; exact card1
    obtain ⟨c₁, hc₁, hc₁L, hn₁, e₁⟩ :=
      path_succ_choose obj map m (insert a L) L' hna (Finset.insert_subset haL hLL)
    obtain ⟨c₂, hc₂, hc₂L, hn₂, e₂⟩ :=
      path_succ_choose obj map m (insert c L) L' hnc (Finset.insert_subset hcL hLL)
    have s1 : ∀ x (hx : x ∈ L') (hx' : x ∉ insert a L)
        (hxn : (L' \ insert x (insert a L)).card = m),
        map (insert a L) c₁ hc₁ ≫ path obj map m (insert c₁ (insert a L)) L' hn₁
          (Finset.insert_subset hc₁L (Finset.insert_subset haL hLL)) =
        map (insert a L) x hx' ≫ path obj map m (insert x (insert a L)) L' hxn
          (Finset.insert_subset hx (Finset.insert_subset haL hLL)) := by
      intro x hx hx' hxn
      exact ih (insert a L) L' c₁ x hc₁ hx' hc₁L hx hn₁ hxn (Finset.insert_subset haL hLL)
    have s2 : ∀ x (hx : x ∈ L') (hx' : x ∉ insert c L)
        (hxn : (L' \ insert x (insert c L)).card = m),
        map (insert c L) c₂ hc₂ ≫ path obj map m (insert c₂ (insert c L)) L' hn₂
          (Finset.insert_subset hc₂L (Finset.insert_subset hcL hLL)) =
        map (insert c L) x hx' ≫ path obj map m (insert x (insert c L)) L' hxn
          (Finset.insert_subset hx (Finset.insert_subset hcL hLL)) := by
      intro x hx hx' hxn
      exact ih (insert c L) L' c₂ x hc₂ hx' hc₂L hx hn₂ hxn (Finset.insert_subset hcL hLL)
    rw [e₁, e₂, s1 c hcL hca card1, s2 a haL hac' card2,
      path_congr obj map m (insert a (insert c L)) (insert c (insert a L)) L'
        (Finset.insert_comm a c L) card2 card1
        (Finset.insert_subset haL (Finset.insert_subset hcL hLL))
        (Finset.insert_subset hcL (Finset.insert_subset haL hLL)), ← Category.assoc (map L a ha),
      comm L a c ha hc hca hac']
    simp only [Category.assoc]

theorem path_succ (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))) (n : ℕ) :
    ∀ (L L' : Finset I) (hn : (L' \ L).card = n + 1) (h : L ⊆ L') (a : I) (ha : a ∉ L)
      (haL : a ∈ L') (hn' : (L' \ insert a L).card = n),
      path obj map (n + 1) L L' hn h =
        map L a ha ≫ path obj map n (insert a L) L' hn' (Finset.insert_subset haL h) := by
  intro L L' hn h a ha haL hn'
  obtain ⟨c, hc, hcL, hnc, e⟩ := path_succ_choose obj map n L L' hn h
  rw [e]
  exact step_indep comm n L L' c a hc ha hcL haL hnc hn' h

theorem comp_eq (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L)))
    (L L' : Finset I) (h : L ⊆ L') (a : I) (ha : a ∉ L) (haL : a ∈ L') :
    comp obj map L L' h =
      map L a ha ≫ comp obj map (insert a L) L' (Finset.insert_subset haL h) := by
  have hpos : 0 < (L' \ L).card := Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨haL, ha⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, (L' \ L).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hn' : (L' \ insert a L).card = n := by
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨haL, ha⟩), hn]; rfl
  rw [← path_eq_comp obj map _ L L' hn h, path_succ comm n L L' hn h a ha haL hn',
    path_eq_comp]

theorem comp_self (L : Finset I) (h : L ⊆ L) : comp obj map L L h = 𝟙 (obj L) := by
  rw [← path_eq_comp obj map 0 L L (by simp) h, path, eqToHom_refl]

theorem comp_comp (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))) (n : ℕ) :
    ∀ (L L' L'' : Finset I) (_hn : (L' \ L).card = n) (h : L ⊆ L') (h' : L' ⊆ L''),
      comp obj map L L' h ≫ comp obj map L' L'' h' = comp obj map L L'' (h.trans h') := by
  induction n with
  | zero =>
    intro L L' L'' hn h h'
    obtain rfl : L = L' := Finset.Subset.antisymm h
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    rw [comp_self, Category.id_comp]
  | succ m ih =>
    intro L L' L'' hn h h'
    obtain ⟨a, haS⟩ : (L' \ L).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨haL, ha⟩ := Finset.mem_sdiff.1 haS
    have hm : (L' \ insert a L).card = m := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem haS, hn]; rfl
    rw [comp_eq comm L L' h a ha haL, comp_eq comm L L'' _ a ha (h' haL), Category.assoc,
      ih _ L' L'' hm]

def functor (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))) :
    CommCube I B where
  obj := obj
  map {L L'} f := comp obj map L L' (leOfHom f)
  map_id L := comp_self L _
  map_comp {L L' L''} f g := (comp_comp comm _ L L' L'' rfl (leOfHom f) (leOfHom g)).symm

theorem structureMap_functor (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
    (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L)))
    (L : Finset I) (a : I) (ha : a ∉ L) : (functor comm).structureMap L a = map L a ha := by
  change comp obj map L (insert a L) _ = _
  rw [comp_eq comm L (insert a L) _ a ha (Finset.mem_insert_self a L), comp_self,
    Category.comp_id]

end OfEdges

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]

theorem existsUnique_of_edges (obj : Finset I → B)
    (map : ∀ (L : Finset I) (a : I), a ∉ L → (obj L ⟶ obj (insert a L)))
    (comm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L)
      (hab : b ∉ insert a L) (hba : a ∉ insert b L), map L a ha ≫ map _ b hab =
        map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L))) :
    ∃! V : CommCube I B, ∃ h : ∀ L, V.obj L = obj L, ∀ (L : Finset I) (a : I) (ha : a ∉ L),
      V.structureMap L a = eqToHom (h L) ≫ map L a ha ≫ eqToHom (h (insert a L)).symm := by
  refine ⟨OfEdges.functor comm, ⟨fun _ => rfl, fun L a ha => ?_⟩, fun V ⟨h, hV⟩ => ?_⟩
  · change _ = 𝟙 _ ≫ map L a ha ≫ 𝟙 _
    rw [OfEdges.structureMap_functor comm L a ha, Category.id_comp, Category.comp_id]
  · have key : ∀ (n : ℕ) (L L' : Finset I) (_hn : (L' \ L).card = n) (hLL : L ⊆ L'),
        V.map (homOfLE hLL) = eqToHom (h L) ≫ OfEdges.comp obj map L L' hLL ≫
          eqToHom (h L').symm := by
      intro n
      induction n with
      | zero =>
        intro L L' hn hLL
        obtain rfl : L = L' := Finset.Subset.antisymm hLL
          (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
        rw [OfEdges.comp_self, Category.id_comp, eqToHom_trans, eqToHom_refl,
          show homOfLE hLL = 𝟙 L from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      | succ m ih =>
        intro L L' hn hLL
        obtain ⟨a, haS⟩ : (L' \ L).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨haL, ha⟩ := Finset.mem_sdiff.1 haS
        have hm : (L' \ insert a L).card = m := by
          rw [Finset.sdiff_insert, Finset.card_erase_of_mem haS, hn]; rfl
        have hLa : insert a L ⊆ L' := Finset.insert_subset haL hLL
        rw [show homOfLE hLL = homOfLE (Finset.subset_insert a L) ≫ homOfLE hLa from
            Subsingleton.elim _ _, CategoryTheory.Functor.map_comp,
          show V.map (homOfLE (Finset.subset_insert a L)) = V.structureMap L a from rfl,
          hV L a ha, ih _ L' hm hLa, OfEdges.comp_eq comm L L' hLL a ha haL]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact CategoryTheory.Functor.ext h fun L L' f => by
      rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _, key _ L L' rfl (leOfHom f)]
      rfl

theorem eq_ofEdges_structureMap (V : CommCube I B) :
    V = OfEdges.functor (obj := V.obj) (map := fun L a _ => V.structureMap L a)
      (fun L a b ha hb hab _ => structureMap_square_of_notMem V L a b
        (fun e => hab (Finset.mem_insert.2 (Or.inl e.symm))) ha hb) := by
  have sq : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L) (hab : b ∉ insert a L)
      (_hba : a ∉ insert b L), V.structureMap L a ≫ V.structureMap (insert a L) b =
        V.structureMap L b ≫ V.structureMap (insert b L) a ≫
          eqToHom (congrArg V.obj (Finset.insert_comm a b L)) :=
    fun L a b ha hb hab _ => structureMap_square_of_notMem V L a b
      (fun e => hab (Finset.mem_insert.2 (Or.inl e.symm))) ha hb
  obtain ⟨W, _, hW⟩ := existsUnique_of_edges V.obj (fun L a _ => V.structureMap L a) sq
  have e1 := hW V ⟨fun _ => rfl, fun L a ha => by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]⟩
  have e2 := hW (OfEdges.functor (obj := V.obj) (map := fun L a _ => V.structureMap L a) sq)
    ⟨fun _ => rfl, fun L a ha => by
      change _ = 𝟙 _ ≫ V.structureMap L a ≫ 𝟙 _
      rw [OfEdges.structureMap_functor sq L a ha, Category.id_comp, Category.comp_id]⟩
  exact e1.trans e2.symm

end CommCube

end CategoryTheory
