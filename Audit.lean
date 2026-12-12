import Books
import Lean

open Lean
set_option pp.funBinderTypes true

#print Books.Packed
#print Books.star
#print Books.nbr
#print Books.Balanced
#print Books.pair
#print Books.paths
#print Books.pages
#print Books.FanAt
#print Books.Contains
#print Books.Blocks
#print Books.lex
#print Books.Ternary.Space
#print Books.Ternary.dir
#print Books.Ternary.palette
#print Books.Ternary.paint
#print Books.Ternary.q
#print Books.Plan
#print Books.Valid
#print Books.cost
#print Books.edges
#print Books.Grows
#print Books.used
#print Books.Copy
#print Books.Forces
#print Books.limit
#print Books.leaves
#print Books.common
#print Books.loss

-- Packing.lean
#check Books.packing
#print axioms Books.packing
#check Books.deficit
#print axioms Books.deficit

-- Model.lean
#check Books.mem_paths
#print axioms Books.mem_paths
#check Books.pair_size
#print axioms Books.pair_size
#check Books.restrict_fan
#print axioms Books.restrict_fan
#check Books.take_fan
#print axioms Books.take_fan
#check Books.size
#print axioms Books.size
#check Books.deg_le
#print axioms Books.deg_le
#check Books.star_sub
#print axioms Books.star_sub
#check Books.star_le
#print axioms Books.star_le
#check Books.path_sum
#print axioms Books.path_sum

-- Forcing.lean
#check Books.surviving
#print axioms Books.surviving
#check Books.robust_book
#print axioms Books.robust_book
#check Books.book
#print axioms Books.book
#check Books.closure
#print axioms Books.closure
#check Books.biclique
#print axioms Books.biclique

-- Blocks.lean
#check Books.block_bound
#print axioms Books.block_bound
#check Books.drop_spine
#print axioms Books.drop_spine
#check Books.block_paths
#print axioms Books.block_paths
#check Books.lex_balance
#print axioms Books.lex_balance
#check Books.lex_blocks
#print axioms Books.lex_blocks

-- Directions.lean
#check Books.Ternary.twice
#print axioms Books.Ternary.twice
#check Books.Ternary.direction
#print axioms Books.Ternary.direction
#check Books.Ternary.balanced
#print axioms Books.Ternary.balanced
#check Books.Ternary.count
#print axioms Books.Ternary.count
#check Books.Ternary.blocks
#print axioms Books.Ternary.blocks

-- Powers.lean
#check Books.Ternary.palette_size
#print axioms Books.Ternary.palette_size
#check Books.Ternary.recurrence
#print axioms Books.Ternary.recurrence
#check Books.Ternary.unbounded
#print axioms Books.Ternary.unbounded
#check Books.Ternary.base_bound
#print axioms Books.Ternary.base_bound
#check Books.Ternary.powers
#print axioms Books.Ternary.powers

-- Forest.lean
#check Books.grow
#print axioms Books.grow
#check Books.core_iff
#print axioms Books.core_iff

-- Classification.lean
#check Books.guarantee
#print axioms Books.guarantee
#check Books.counterexamples
#print axioms Books.counterexamples
#check Books.degree_two
#print axioms Books.degree_two
#check Books.positive
#print axioms Books.positive
#check Books.classification
#print axioms Books.classification
#check Books.leaves_ok
#print axioms Books.leaves_ok
#check Books.switch
#print axioms Books.switch
#check Books.thirteen
#print axioms Books.thirteen

-- Squares.lean
#check Books.squares
#print axioms Books.squares

-- Resilience.lean
#check Books.overlap
#print axioms Books.overlap
#check Books.row_bound
#print axioms Books.row_bound
#check Books.removal
#print axioms Books.removal
#check Books.robust_pair
#print axioms Books.robust_pair
#check Books.edge_resilience
#print axioms Books.edge_resilience
#check Books.recolor
#print axioms Books.recolor

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Books).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
