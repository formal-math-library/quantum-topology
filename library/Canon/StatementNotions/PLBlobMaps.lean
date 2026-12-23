/-
Maps of blob complexes given by homeomorphisms, gluings and disjoint unions.
-/
import Canon.Lemmas.StatementNotions.PLBlobChain.Gluing
import Canon.Lemmas.StatementNotions.PLBlobChain.Union

/-!
# Maps of blob complexes

Homeomorphisms, gluings and disjoint unions of manifolds act on fields and on blobs with their
labels.  This determines chain maps of the blob complexes.

## Main definitions

* `PLBlob.LocalRelations.IsPushMap h f`: the chain map `f` glues blob diagrams.
* `PLBlob.LocalRelations.push U h hC`: the chain map of a homeomorphism or a gluing.
* `PLBlob.LocalRelations.IsSumMap i j f`: the chain map `f` unites blob diagrams.
* `PLBlob.LocalRelations.sum U h hC`: the chain map of a disjoint union.
* `PLBlob.SystemOfFields.GluesTo g c c'`: the boundary value `c` glues to `c'`.
* `PLBlob.LocalRelations.glue U g h`: the gluing map.

## Main results

* `PLBlob.LocalRelations.existsUnique_isPushMap`, `PLBlob.LocalRelations.existsUnique_isSumMap`:
  exactly one chain map glues or unites blob diagrams.
* `PLBlob.LocalRelations.push_chain`, `PLBlob.LocalRelations.pairing_sum_chain`: the values on blob
  diagrams.
-/

open Function CategoryTheory MonoidalCategory PLTopology FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Y Z W : Manifold (n + 1)}

/-- The blobs `B'` of `W` with the labels `v'` are the **images** of the blobs `B` of `X` with the
labels `v` under the map `p`: there are homeomorphisms of the balls over `W`, which take the labels
`v` to `v'`. -/
def SystemOfFields.IsImage {K : Type w} [AddCommMonoid K] (p : X → W) {m : ℕ} (B : Fin m → Blob X)
    (v : ∀ b : Blob X, S.Field b.ball →₀ K) (B' : Fin m → Blob W)
    (v' : ∀ b : Blob W, S.Field b.ball →₀ K) : Prop :=
  ∀ i, ∃ e : (B i).ball.Homeo (B' i).ball,
    (B' i).map ∘ e = p ∘ (B i).map ∧ v' (B' i) = (v (B i)).mapDomain (S.map e)

namespace LocalRelations

open SystemOfFields SignedTuples

variable {K : Type w} [CommRing K]

theorem isImage_iff {p : X → W} (hp : IsPart p) {m : ℕ} {B : Fin m → Blob X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} {B' : Fin m → Blob W} {v'} : S.IsImage p B v B' v' ↔
      ∀ i, (B i).push hp = B' i ∧ v' (B' i) = S.pushLabels p v (B' i) := by
  refine forall_congr' fun i => ⟨?_, fun ⟨h, hv⟩ => ?_⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨(Blob.push_eq_iff hp).2 ⟨e, he⟩, hv.trans (pushLabels_eq hp e he).symm⟩
  · obtain ⟨e, he⟩ := (Blob.push_eq_iff hp).1 h
    exact ⟨e, he, hv.trans (pushLabels_eq hp e he)⟩

section Push

variable {U : LocalRelations S K} (h : GluingSequence X W) {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)}

/-- The chain map `f` **glues** blob diagrams.  Let `h` be a gluing decomposition of `W` that starts
at `X`, for instance a homeomorphism or a single gluing.  Then the field of every blob diagram on
`X` with boundary value in `C` can be glued, the glued field has its boundary value in `C'`, and `f`
takes the diagram to the one with the glued field and with the images of the blobs and labels.

See more: morrison-walker-blob-complex p.26 ; morrison-walker-blob-complex p.24 -/
def IsPushMap (f : U.blobComplex C ⟶ U.blobComplex C') : Prop :=
  ∀ (m : ℕ) (B : Fin m ↪ Blob X) x v, U.IsDiagram C (entries B) x v →
    ∃ (B' : Fin m ↪ Blob W) (w : S.Field W) (v' : ∀ b : Blob W, S.Field b.ball →₀ K),
      (S.Splits h w x ∧ S.bd w ∈ C') ∧ S.IsImage h.proj B v B' v' ∧
        f.f m (U.chain C B x v) = U.chain C' B' w v'

variable {h}

theorem IsPushMap.f_chain {f : U.blobComplex C ⟶ U.blobComplex C'} (hf : IsPushMap h f) {m : ℕ}
    {B : Fin m ↪ Blob X} {B' : Fin m ↪ Blob W} {x v w v'} (hx : U.IsDiagram C (entries B) x v)
    (hw : S.Restricts h.proj w x) (hB : S.IsImage h.proj B v B' v') :
    f.f m (U.chain C B x v) = U.chain C' B' w v' := by
  obtain ⟨B'', w', v'', ⟨hw', -⟩, hB', e⟩ := hf m B x v hx
  rw [isImage_iff h.isPart_proj] at hB hB'
  obtain rfl : B'' = B' := DFunLike.ext _ _ fun i => (hB' i).1.symm.trans (hB i).1
  obtain rfl := S.eq_of_restricts_surjective h.proj_surjective hw hw'.restricts_proj
  exact e.trans (chain_congr fun i => (hB' i).2.trans (hB i).2.symm)

variable (h) (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')

variable (U) in
include hC in
/-- **Exactly one chain map** glues blob diagrams. -/
theorem existsUnique_isPushMap : ∃! f : U.blobComplex C ⟶ U.blobComplex C', IsPushMap h f := by
  have hB {m : ℕ} (B : Fin m ↪ Blob X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
      S.IsImage h.proj B v (B.trans (pushEmb h)) (S.pushLabels h.proj v) :=
    (isImage_iff h.isPart_proj).2 fun _ => ⟨rfl, rfl⟩
  refine existsUnique_of_exists_of_unique ⟨U.pushHom h hC, fun m B x v hx => ?_⟩
    fun f g hf hg => blobComplex_hom_ext fun B x v hx => ?_
  · obtain ⟨w, hw, hwC⟩ := hC x hx.1.2
    exact ⟨_, w, _, ⟨hw, hwC⟩, hB B v, U.pushHom_chain h hC hx hw⟩
  · obtain ⟨w, hw, -⟩ := hC x hx.1.2
    rw [hf.f_chain hx hw.restricts_proj (hB B v), hg.f_chain hx hw.restricts_proj (hB B v)]

variable (U)

/-- The chain map of blob complexes given by **gluing**.  Let `h` be a gluing decomposition of `W`
that starts at `X`, for instance a homeomorphism or a single gluing, and let all fields on `X` with
boundary values in `C` be fields that can be glued, with boundary values in `C'`.  The chain map
glues the fields and keeps the blobs and their labels.

See more: morrison-walker-blob-complex p.8 ; morrison-walker-blob-complex p.26 -/
def push : U.blobComplex C ⟶ U.blobComplex C' := (U.existsUnique_isPushMap h hC).exists.choose

theorem isPushMap_push : IsPushMap h (U.push h hC) :=
  (U.existsUnique_isPushMap h hC).exists.choose_spec

theorem push_chain {m : ℕ} {B : Fin m ↪ Blob X} {x v w} (hx : U.IsDiagram C (entries B) x v)
    (hw : S.Splits h w x) : (U.push h hC).f m (U.chain C B x v) =
      U.chain C' (B.trans (pushEmb h)) w (S.pushLabels h.proj v) :=
  (U.isPushMap_push h hC).f_chain hx hw.restricts_proj
    ((isImage_iff h.isPart_proj).2 fun _ => ⟨rfl, rfl⟩)

end Push

section Sum

variable {U : LocalRelations S K} {i : X → Z} {j : Y → Z} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field Y.boundary)} {C'' : Set (S.Field Z.boundary)}

variable (i j) in
/-- The chain map `f` **unites** blob diagrams.  The manifold `Z` is the disjoint union of `X` and
`Y`, and `f` takes two blob diagrams on `X` and on `Y` to the one with the union of the fields,
which has its boundary value in `C''`, and with the images of the blobs and labels, where the blobs
of `X` come before those of `Y`.

See more: morrison-walker-blob-complex p.24 -/
def IsSumMap (f : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex C'') : Prop :=
  Manifold.IsSum i j ∧ ∀ (p q : ℕ) (B : Fin p ↪ Blob X) (B' : Fin q ↪ Blob Y) x v y u,
    U.IsDiagram C (entries B) x v → U.IsDiagram C' (entries B') y u →
      ∃ (D : Fin (p + q) ↪ Blob Z) (z : S.Field Z) (w : ∀ b : Blob Z, S.Field b.ball →₀ K),
        (S.Restricts i z x ∧ S.Restricts j z y ∧ S.bd z ∈ C'') ∧
          (S.IsImage i B v (D ∘ Fin.castAdd q) w ∧ S.IsImage j B' u (D ∘ Fin.natAdd p) w) ∧
            pairing f rfl (U.chain C B x v) (U.chain C' B' y u) = U.chain C'' D z w

theorem isImage_union_iff (h : Manifold.IsSum i j) {p q : ℕ} {B : Fin p ↪ Blob X}
    {B' : Fin q ↪ Blob Y} {D : Fin (p + q) ↪ Blob Z} {v : ∀ b : Blob X, S.Field b.ball →₀ K} {u w} :
    S.IsImage i B v (D ∘ Fin.castAdd q) w ∧ S.IsImage j B' u (D ∘ Fin.natAdd p) w ↔
      D = append (Blob.sumEmb h) rfl B B' ∧
        ∀ l, w (D l) = S.pushLabels i v (D l) + S.pushLabels j u (D l) := by
  rw [isImage_iff h.isPart, isImage_iff (IsSum.symm h).isPart]
  exact eq_append_iff h

theorem IsSumMap.pairing_chain {f : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex C''}
    (hf : IsSumMap i j f) {p q m : ℕ} (hm : p + q = m) {B : Fin p ↪ Blob X} {B' : Fin q ↪ Blob Y}
    {x v y u z} (hx : U.IsDiagram C (entries B) x v) (hy : U.IsDiagram C' (entries B') y u)
    (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    pairing f hm (U.chain C B x v) (U.chain C' B' y u) =
      U.chain C'' (append (Blob.sumEmb hf.1) hm B B') z fun c =>
        S.pushLabels i v c + S.pushLabels j u c := by
  subst hm
  obtain ⟨D, z', w, ⟨hx', hy', -⟩, hD, e⟩ := hf.2 p q B B' x v y u hx hy
  obtain ⟨rfl, hw⟩ := (isImage_union_iff hf.1).1 hD
  obtain rfl := S.eq_of_restricts_summands hf.1 hxz hyz hx' hy'
  exact e.trans (chain_congr hw)

variable (h : Manifold.IsSum i j)
  (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ C'')

variable (U) in
include h hC in
/-- **Exactly one chain map** unites blob diagrams. -/
theorem existsUnique_isSumMap :
    ∃! f : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex C'', IsSumMap i j f := by
  refine existsUnique_of_exists_of_unique ⟨U.sumHom h hC, h, fun p q B B' x v y u hx hy => ?_⟩
    fun f g hf hg => tensor_hom_ext fun B B' x v y u hx hy => ?_
  · obtain ⟨z, hxz, hyz⟩ := S.exists_sum h x y
    exact ⟨_, z, _, ⟨hxz, hyz, hC x y z hxz hyz hx.1.2 hy.1.2⟩,
      (isImage_union_iff h).2 ⟨rfl, fun _ => rfl⟩, U.pairing_sumHom_chain h hC rfl hx hy hxz hyz⟩
  · obtain ⟨z, hxz, hyz⟩ := S.exists_sum h x y
    rw [hf.pairing_chain rfl hx hy hxz hyz, hg.pairing_chain rfl hx hy hxz hyz]

variable (U)

/-- The chain map of blob complexes given by the **disjoint union** `Z` of `X` and `Y`.  It unites
the fields, the blobs and their labels, and puts the blobs of `X` before those of `Y`.

See more: morrison-walker-blob-complex p.24 ; morrison-walker-blob-complex p.8 -/
def sum : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex C'' :=
  (U.existsUnique_isSumMap h hC).exists.choose

theorem isSumMap_sum : IsSumMap i j (U.sum h hC) :=
  (U.existsUnique_isSumMap h hC).exists.choose_spec

theorem pairing_sum_chain {p q m : ℕ} (hm : p + q = m) {B : Fin p ↪ Blob X} {B' : Fin q ↪ Blob Y}
    {x v y u z} (hx : U.IsDiagram C (entries B) x v) (hy : U.IsDiagram C' (entries B') y u)
    (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    pairing (U.sum h hC) hm (U.chain C B x v) (U.chain C' B' y u) =
      U.chain C'' (append (Blob.sumEmb h) hm B B') z fun c =>
        S.pushLabels i v c + S.pushLabels j u c :=
  (U.isSumMap_sum h hC).pairing_chain hm hx hy hxz hyz

end Sum

end LocalRelations

/-- The boundary value `c` on `X` **glues to** the boundary value `c'` on `Z` along the gluing `g`:
the restrictions of `c` to the two copies of the seam agree, and the restriction of `c` to the rest
`R` of the boundary, which is mapped onto the boundary of `Z`, is the restriction of `c'`.

See more: morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.26 -/
def SystemOfFields.GluesTo (g : Gluing X Z) (c : S.Field X.boundary) (c' : S.Field Z.boundary) :
    Prop :=
  (∃ y, S.Restricts g.fst c y ∧ S.Restricts g.snd c y) ∧
    ∃ (R : Manifold n) (r : R → X.boundary) (s : R → Z.boundary) (a : S.Field R),
      IsPL r ∧ Function.Injective r ∧ Surjective s ∧ (∀ p, Z.incl (s p) = g.proj (X.incl (r p))) ∧
        S.Restricts r c a ∧ S.Restricts s c' a

theorem SystemOfFields.GluesTo.exists_splits {g : Gluing X Z} {c : S.Field X.boundary}
    {c' : S.Field Z.boundary} (h : S.GluesTo g c c') (x : S.Field X) (hx : S.bd x = c) :
    ∃ z, S.Splits (.glue g (.homeo (.refl _))) z x ∧ S.bd z = c' := by
  obtain ⟨⟨y, hy, hy'⟩, R, r, s, a, hr', -, hs, hrs, hr, hsa⟩ := h
  subst hx
  obtain ⟨z, hz⟩ := S.exists_glue g x y (S.restricts_comp (S.restricts_bd x) hy)
    (S.restricts_comp (S.restricts_bd x) hy')
  refine ⟨z, ⟨z, S.restricts_id z, hz⟩, ?_⟩
  have h := S.restricts_comp hz (S.restricts_comp (S.restricts_bd x) hr)
  have e : g.proj ∘ X.incl ∘ r = Z.incl ∘ s := funext fun p => (hrs p).symm
  rw [e] at h
  have hs' : IsPL s := (isPL_iff_val fun p => congrArg Subtype.val (congrFun e p)).1
    (g.isPL_proj.comp (X.isPL_incl.comp hr'))
  exact S.eq_of_restricts_surjective hs (S.restricts_of_comp hs' (S.restricts_bd z) h) hsa

variable {K : Type w} [CommRing K] (U : LocalRelations S K)

/-- The **gluing map** of blob complexes for boundary values in `C` that glue to boundary values
in `C'`: the blobs of `X` become blobs of the glued manifold, and the fields are glued.

See more: morrison-walker-blob-complex p.26 -/
def LocalRelations.glue (g : Gluing X Z) {C : Set (S.Field X.boundary)}
    {C' : Set (S.Field Z.boundary)} (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c') :
    U.blobComplex C ⟶ U.blobComplex C' :=
  U.push (.glue g (.homeo (.refl _))) fun x hx =>
    let ⟨_, hc', h⟩ := h _ hx
    let ⟨z, hz, hz'⟩ := h.exists_splits x rfl
    ⟨z, hz, hz' ▸ hc'⟩

end PLBlob

end
