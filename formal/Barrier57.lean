/-
  A full-square obstruction to reconfiguration.
  Tested with Lean 4.36.0 and its standard library. No external libraries.
  A board is represented by a list of distinct points in arbitrary order.
-/
import Std
namespace NoThree
abbrev Pt := Nat × Nat
abbrev Board := List Pt
abbrev Edge := Pt × Pt

def Inside (n : Nat) (p : Pt) : Prop := p.1 < n ∧ p.2 < n

-- Expansion of the zero determinant, with both sides nonnegative.
def OnLine (p a b : Pt) : Prop :=
  p.1 * a.2 + a.1 * b.2 + b.1 * p.2 = p.2 * a.1 + a.2 * b.1 + b.2 * p.1

instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by unfold Inside; infer_instance
instance (p a b : Pt) : Decidable (OnLine p a b) := by unfold OnLine; infer_instance

def Safe (n : Nat) (s : Board) : Prop :=
  s.Nodup ∧ (∀ a ∈ s, Inside n a) ∧
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b

instance (n : Nat) (s : Board) : Decidable (Safe n s) := by unfold Safe; infer_instance

-- These are weaker step conditions than single-point updates.
-- The proof allows *any* deletion or insertion without mixing the two.
-- In particular lists may be reordered.
inductive Path (n floor : Nat) (start : Board) : Board → Prop
  | initial : Safe n start → floor ≤ start.length → Path n floor start start
  | move {u v} : Path n floor start u → Safe n v → floor ≤ v.length →
      (u ⊆ v ∨ v ⊆ u) → Path n floor start v

def ends (ls : List Edge) : Board := ls.flatMap fun e => [e.1, e.2]

def gate (p : Pt) (s : Board) : List Edge :=
  s.flatMap fun a =>
    ((s.filter fun b => decide ((a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) ∧
                                 OnLine p a b))).map fun b => (a,b)

def Strong (n r : Nat) (s : Board) : Prop :=
  ∀ x ∈ List.range n, ∀ y ∈ List.range n,
    (x,y) ∈ s ∨ (r ≤ (gate (x,y) s).length ∧ (ends (gate (x,y) s)).Nodup)
instance (n r : Nat) (s : Board) : Decidable (Strong n r s) := by
  unfold Strong; infer_instance

theorem inGate {p : Pt} {s : Board} {e : Edge} (h : e ∈ gate p s) :
    e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ OnLine p e.1 e.2 := by
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hb, hq⟩ := List.mem_filter.mp hb
  obtain ⟨hab, line⟩ := of_decide_eq_true hq
  refine ⟨ha, hb, ?_, line⟩
  change a ≠ b
  intro h
  subst b
  simp at hab

def absent (s : Board) (e : Edge) : Pt := if e.1 ∈ s then e.2 else e.1

theorem absent_sublist (u : Board) (ls : List Edge) :
    (ls.map (absent u)).Sublist (ends ls) := by
  induction ls with
  | nil => exact List.Sublist.slnil
  | cons e ls ih =>
    change (absent u e :: ls.map (absent u)).Sublist (e.1 :: e.2 :: ends ls)
    unfold absent
    split
    · exact (ih.cons_cons e.2).cons e.1
    · exact (ih.cons e.2).cons_cons e.1

theorem budget {u v s : Board} {n : Nat} {p : Pt}
    (hu : Safe n u) (hv : Safe n v) (huv : u ⊆ v) (hus : u ⊆ s)
    (hp : p ∈ v) (out : p ∉ s) (nodup : (ends (gate p s)).Nodup) :
    (gate p s).length + u.length ≤ s.length := by
  have h : ∀ q ∈ (gate p s).map (absent u), q ∈ s ∧ q ∉ u := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,b,ne,line⟩ := inGate he
    have na : p ≠ e.1 := fun h => out (h.symm ▸ a)
    have nb : p ≠ e.2 := fun h => out (h.symm ▸ b)
    unfold absent
    split
    · rename_i ha
      exact ⟨b, fun hb => hv.2.2 p hp _ (huv ha) _ (huv hb) na nb ne line⟩
    · rename_i ha
      exact ⟨a,ha⟩
  have d : ((gate p s).map (absent u) ++ u).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(absent_sublist u _).nodup nodup, hu.1, ?_⟩
    intro a ha b hb hEq
    exact (h a ha).2 (hEq.symm ▸ hb)
  have sub : (gate p s).map (absent u) ++ u ⊆ s := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (h a ha).1
    · exact hus ha
  simpa only [List.length_append, List.length_map] using d.length_le_of_subset sub

theorem cap_path {n r floor : Nat} {s t : Board}
    (witness : Strong n r s) (cut : s.length < r + floor)
    (path : Path n floor s t) : t ⊆ s ∧ Safe n t ∧ floor ≤ t.length := by
  induction path with
  | initial hs hsize => exact ⟨fun _ h => h, hs, hsize⟩
  | @move u v _ hv hsize change ih =>
    obtain ⟨hus,hu,large⟩ := ih
    refine ⟨?_,hv,hsize⟩
    rcases change with h|h
    · intro p hp
      have inside := hv.2.1 p hp
      obtain hpS|⟨num,nodup⟩ :=
        witness p.1 (List.mem_range.mpr inside.1) p.2 (List.mem_range.mpr inside.2)
      · exact hpS
      · by_cases old : p ∈ s
        · exact old
        · have bound := budget hu hv h hus hp old nodup
          exact False.elim ((Nat.not_le_of_gt cut) (Nat.le_trans (Nat.add_le_add num large) bound))
    · exact List.Subset.trans h hus

theorem cannot_grow {n r floor : Nat} {s t : Board}
    (witness : Strong n r s) (cut : s.length < r + floor) (path : Path n floor s t) :
    t.length ≤ s.length := by
  obtain ⟨sub,safe,_⟩ := cap_path witness cut path
  exact safe.1.length_le_of_subset sub

end NoThree

namespace NoThree.Example57

def start : Board := [
  (27,0),(32,0),(17,1),(34,1),(4,2),(25,2),(14,3),(17,3),(20,4),
  (53,4),(30,5),(36,5),(9,6),(12,6),(36,7),(45,7),(14,8),(42,8),
  (20,9),(49,9),(7,10),(44,10),(10,11),(29,11),(39,12),(49,12),(8,13),
  (34,13),(47,14),(52,14),(15,15),(40,15),(12,16),(26,16),(52,17),(54,17),
  (28,18),(33,18),(5,19),(7,19),(46,20),(51,20),(1,21),(13,21),(18,22),
  (24,22),(0,23),(24,23),(32,24),(33,24),(5,25),(53,25),(11,26),(39,26),
  (18,27),(55,27),(0,28),(37,28),(16,29),(44,29),(2,30),(50,30),(22,31),
  (23,31),(31,32),(55,32),(31,33),(37,33),(42,34),(54,34),(4,35),(9,35),
  (48,36),(50,36),(22,37),(27,37),(1,38),(3,38),(29,39),(43,39),(15,40),
  (40,40),(3,41),(8,41),(21,42),(47,42),(6,43),(16,43),(26,44),(45,44),
  (11,45),(48,45),(6,46),(35,46),(13,47),(41,47),(10,48),(19,48),(43,49),
  (46,49),(19,50),(25,50),(2,51),(35,51),(38,52),(41,52),(30,53),(51,53),
  (21,54),(38,54),(23,55),(28,55)]

def larger : Board := [
  (27,0),(30,0),(23,1),(39,1),(21,2),(27,2),(14,3),(17,3),(5,4),
  (46,4),(43,5),(52,5),(16,6),(34,6),(7,7),(18,7),(30,8),(31,8),
  (23,9),(41,9),(4,10),(12,10),(16,11),(37,11),(19,12),(46,12),(5,13),
  (28,13),(24,14),(53,14),(9,15),(36,15),(45,16),(50,16),(1,17),(53,17),
  (31,18),(49,18),(11,19),(44,19),(15,20),(32,20),(22,21),(54,21),(6,22),
  (35,22),(47,23),(55,23),(20,24),(42,24),(8,25),(18,25),(0,26),(8,26),
  (54,27),(56,27),(13,28),(43,28),(0,29),(2,29),(48,30),(56,30),(38,31),
  (48,31),(14,32),(36,32),(1,33),(9,33),(21,34),(50,34),(2,35),(34,35),
  (24,36),(41,36),(12,37),(45,37),(7,38),(25,38),(3,39),(55,39),(6,40),
  (11,40),(20,41),(47,41),(3,42),(32,42),(28,43),(51,43),(10,44),(37,44),
  (19,45),(40,45),(44,46),(52,46),(15,47),(33,47),(25,48),(26,48),(38,49),
  (49,49),(22,50),(40,50),(4,51),(13,51),(10,52),(51,52),(39,53),(42,53),
  (29,54),(35,54),(17,55),(33,55),(26,56),(29,56)]


-- The concrete computations use Lean's compiled decision procedure.
-- The path argument above is a general proof without finite path enumeration.
theorem checked : Safe 57 start ∧ Safe 57 larger ∧ Strong 57 4 start := by
  native_decide

set_option maxRecDepth 4096 in
theorem example_57 :
    Safe 57 start ∧ start.length = 112 ∧
    Safe 57 larger ∧ larger.length = 114 ∧
    ∀ finish : Board, Path 57 109 start finish → finish.length ≤ 112 := by
  obtain ⟨hs,ht,hg⟩ := checked
  refine ⟨hs,rfl,ht,rfl,?_⟩
  exact fun _ path => cannot_grow hg (show 112 < 4 + 109 by decide) path

#print axioms example_57
end NoThree.Example57
