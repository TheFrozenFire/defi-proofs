# Hub labels

A label is the directed quote from a token to one hub. The opposite direction is a different label. Search from one token to another meets on a hub named by both labels. When both labels name the same hub, the candidate is the two-hop quote, and its subadditivity is `two_hop_subadditive` in `rocq/route/MultiHop.v`. When the labels name different hubs, the candidate inserts the quote from the first hub to the second (`two_hub_num`, `two_hub_den` in `rocq/route/Hub.v`). The direct quote stays in the candidate set.

## The nested quote

Zero input on the two-hop quotes zero (`hop_zero_input`). On positive reserves the denominator stays positive (`hop_den_pos`). A larger input does not lower the cleared quote (`hop_monotone`), and the increase is strict when every reserve, every multiplier, and the input step are positive (`hop_strict_monotone`).

The three-hop nesting has the same shape. Zero input quotes zero (`two_hub_zero`). The denominator stays positive on positive reserves (`two_hub_den_pos`). A larger input does not lower the cleared quote (`two_hub_monotone`), and the increase is strict under that same positivity (`two_hub_strict_monotone`).

## The choice

Each candidate enters as a cleared cross key: its numerator times the other quote's denominator. The choice is the maximum of those keys.

Both keys sit at or under the maximum (`label_choice_admits_both`). The two orders agree (`label_choice_order`). A third key cannot lower the maximum (`added_label_cannot_lower`). The three-way maximum equals one of the three keys (`label_choice_is_one_candidate`). The direct key wins when its cross product is at least the via key (`larger_cross_wins`).

## Witnesses

One pool, reserves 10 and 100, input 10: the two directions have different cross keys (`direction_quotes_differ`).

Hub reserves 1000 and 100 against hub reserves 10 and 20. At input 10 the second hub wins, and at input 1000 the first hub wins (`hub_winner_depends_on_size`).

First leg and outer reserves 8 and 8, input 8. Middle reserves 4 and 16 against middle reserves 16 and 4 have different cross keys (`hub_order_differs`).

Direct reserves 100 and 10, input 10. Two hub legs of reserves 50 and 20 beat the direct pool. A bridge of reserves 10 and 50 beats both (`hub_index_misses_outside_bridge`).
