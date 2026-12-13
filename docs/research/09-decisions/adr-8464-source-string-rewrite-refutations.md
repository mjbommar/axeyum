# ADR-8464: Check exact string rewrites against source

Status: accepted
Date: 2026-12-13

Index-summary: Bind a false rewrite conjunct or a containment contradiction to its typed flat SMT-LIB source.

The SMT-LIB parser has a bounded-work exact normalizer for string
identities. This decision exposes a certificate when a guaranteed
conjunct normalizes to false or two containment requirements conflict.
The certificate carries the original commands and cites the applicable
conjuncts in deterministic traversal order.

The checker admits a flat single-check source with Bool, Int, and
String constants and the supported Boolean and string operations.
It checks the sorts of each active assertion. It rejects macro and
binding scopes, shadowed operators, multiple checks, and out-of-scope
premises. Declarations precede assertions. Context admission bounds
the retained source to 2,048 nodes, depth 32, and 32 KiB of token text. The rewrite engine
also retains its own work limit.

Replay locates the cited active conjuncts and checks the selected rule.
The rewrite rule requires exact reduction to Boolean false. The containment
rule requires the same subject and a literal negative needle that is a
factor of the positive needle. Both paths limit comparison work. This check
uses the original source semantics and avoids the packed arena and
the decision solver. The text wrapper binds the certificate to its
source commands. The report preserves existing regex, word-clash,
and length evidence priority. This certificate is checked in-tree.
